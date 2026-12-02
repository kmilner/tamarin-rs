//! The Maude subprocess behind a session on the maude backend: the
//! process state and its transport (start-up, the line-oriented exchange
//! up to the `Maude> ` prompt, the IO trace), spawning, the reaper of the
//! child process, and the registration of variable names.

use std::io::{Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use super::*;

const PROMPT: &[u8] = b"Maude> ";

pub(super) struct MaudeProcessInner {
    pub(super) backend: AlgebraBackend,
    pub(super) maude_path: String,
    pub(super) child: Arc<Mutex<MaudeChildReaper>>,
    pub(super) initialized: bool,
    /// All x0 .. x{ordered_variables - 1} have been read in a consistent
    /// order. This belongs to the subprocess, not the shared reply cache.
    pub(super) ordered_variables: u64,
    pub(super) stdin: Option<ChildStdin>,
    pub(super) stdout: Option<ChildStdout>,
    pub(super) stats: SessionStats,
    /// The theory signature — immutable after `start()`.  Shared (`Arc`) with
    /// the owning `AlgebraSession` so reads via `AlgebraSession::maude_sig()` are a
    /// refcount bump rather than a deep clone taken under this IPC mutex.
    pub(super) sig: Arc<MaudeSig>,
    /// The session's caches, for the failure latch alone: a native or
    /// proved-only session asked for a Maude exchange records that here.
    pub(super) caches: Arc<SessionCaches>,
}

/// Cached `TAM_DBG_MAUDE_IO` / `TAM_DBG_MAUDE_IO_FILTER` configuration.
/// Both env vars are constant for the process; `execute()` is the single
/// chokepoint for every Maude IPC round-trip, so read them once instead
/// of per call.  Returns `(trace_enabled, trace_full, filter)` preserving
/// the exact 3-way `TAM_DBG_MAUDE_IO` semantics (`""` / `"full"` / other)
/// and the substring `filter` value.
fn maude_io_trace_config() -> &'static (bool, bool, String) {
    static CFG: std::sync::OnceLock<(bool, bool, String)> = std::sync::OnceLock::new();
    CFG.get_or_init(|| {
        let trace_mode = std::env::var("TAM_DBG_MAUDE_IO").unwrap_or_default();
        let trace_enabled = !trace_mode.is_empty();
        let trace_full = trace_mode == "full";
        let filter = std::env::var("TAM_DBG_MAUDE_IO_FILTER").unwrap_or_default();
        (trace_enabled, trace_full, filter)
    })
}

impl MaudeProcessInner {
    fn unsupported_native_operation(&self, operation: &'static str) -> AlgebraError {
        self.caches.fail(|| NativeFailure::Unsupported(operation))
    }

    fn require_maude(&self, operation: &'static str) -> Result<(), AlgebraError> {
        if !self.backend.uses_maude() {
            return Err(self.unsupported_native_operation(operation));
        }
        Ok(())
    }

    pub(super) fn with_cancellation<T>(
        &mut self,
        work: impl FnOnce(&mut Self) -> Result<T, AlgebraError>,
    ) -> Result<T, AlgebraError> {
        cancellation::check()?;
        let child = self.child.clone();
        let _registration = cancellation::current().map(|token| {
            token.on_cancel(move || {
                child.lock().unwrap().invalidate();
            })
        });
        // The timed I/O mutex does not poison on panic. Fail closed if an
        // exchange unwinds, so its unread reply can never reach another job.
        let result = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(self))) {
            Ok(result) => result,
            Err(panic) => {
                self.initialized = false;
                self.child.lock().unwrap().invalidate();
                std::panic::resume_unwind(panic);
            }
        };
        // A cancelled or failed exchange invalidates this connection.
        // Keep complete memo entries, but discard its pipes before reuse.
        if result.is_err() {
            self.initialized = false;
            self.child.lock().unwrap().invalidate();
        }
        cancellation::check()?;
        result
    }

    pub(super) fn initialize(&mut self) -> Result<(), AlgebraError> {
        self.require_maude("Maude initialization")?;
        {
            let mut reaper = self.child.lock().unwrap();
            cancellation::check()?;
            if reaper.child.is_none() {
                if !reaper.restart {
                    return Err(AlgebraError::Other("Maude exited unexpectedly".into()));
                }
                let (stdin, stdout, child) = spawn_maude(&self.maude_path)?;
                self.stdin = Some(stdin);
                self.stdout = Some(stdout);
                reaper.child = Some(child);
                reaper.restart = false;
                self.initialized = false;
            }
        }
        if !self.initialized {
            self.ordered_variables = 0;
            self.read_until_prompt()?;
            for cmd in [
                "set show command off .\n",
                "set show timing off .\n",
                "set show stats off .\n",
            ] {
                self.execute_raw(cmd.as_bytes())?;
            }
            self.execute_raw(pp_theory(&self.sig).as_bytes())?;
            // VariableSymbol's order also depends on when the sort is first
            // used. Register every wire sort, plus the kind used for internal
            // unification variables, before queries can choose that order.
            // Reuse one name: this initializes the theory's finite sort set,
            // not an arbitrary bound on the number of input variables.
            let sorts = ["Msg", "Fresh", "Pub", "Node", "TOP", "[TOP]"];
            let mut cmd = String::from("parse in MSG : ");
            for sort in sorts
                .into_iter()
                .chain(self.sig.enable_nat.then_some("TamNat"))
            {
                cmd.push_str("cons(x0:");
                cmd.push_str(sort);
                cmd.push(',');
            }
            cmd.push_str("nil");
            cmd.extend(std::iter::repeat_n(
                ')',
                sorts.len() + usize::from(self.sig.enable_nat),
            ));
            cmd.push_str(" .\n");
            let reply = self.execute_raw(cmd.as_bytes())?;
            check_name_registration(&reply)?;
            self.ordered_variables = 1;
            self.initialized = true;
        }
        Ok(())
    }

    /// Complete an optional worker's admission while it owns the transport.
    pub(super) fn prepare_worker(&mut self) -> Result<(), AlgebraError> {
        let running = self.child.lock().unwrap().is_running();
        let replace = match running {
            Ok(running) => !running,
            // Some kernels cannot observe exit without reaping. A real
            // round trip checks the existing connection under the startup
            // cancellation scope. initialize() checks an uninitialized one.
            Err(_) if self.initialized => self.execute_raw(b"set show timing off .\n").is_err(),
            Err(_) => false,
        };
        if replace {
            self.child.lock().unwrap().invalidate();
        }
        self.initialize()
    }

    pub(super) fn execute(
        &mut self,
        cmd: &[u8],
        variable_bound: u64,
    ) -> Result<Vec<u8>, AlgebraError> {
        self.require_maude("Maude execution")?;
        self.with_cancellation(|inner| {
            inner.initialize()?;
            inner.ensure_variable_names(variable_bound)?;
            inner.execute_raw(cmd)
        })
    }

    /// Maude compares variable names by their process-local intern ids. The
    /// identical theory establishes the same initial order in every worker;
    /// introduce all remaining input names in increasing numeric order before
    /// a query can introduce them in term traversal order. Grow geometrically
    /// so there are only O(log N) extra exchanges over a process's lifetime,
    /// with no fixed bound on the size of a query.
    ///
    /// Maude's own #/% names are separate families: unification's intermediate
    /// fresh variables have kind sorts, and completed substitutions / variants
    /// rename their variables into one fresh family. The generators used by
    /// these commands allocate each family from index zero in increasing order.
    /// Equation variable names are already interned by module loading, before
    /// any fresh names. Positions relative to subsequently introduced input
    /// names need not be fixed; the order within each family does.
    fn ensure_variable_names(&mut self, required: u64) -> Result<(), AlgebraError> {
        if required <= self.ordered_variables {
            return Ok(());
        }
        let end = required.checked_next_power_of_two().unwrap_or(required);
        let cmd = name_order_command(self.ordered_variables, end);
        let reply = self.execute_raw(cmd.as_bytes())?;
        check_name_registration(&reply)?;
        self.ordered_variables = end;
        Ok(())
    }

    pub(super) fn write_line(&mut self, line: &[u8]) -> Result<(), AlgebraError> {
        let stdin = self
            .stdin
            .as_mut()
            .ok_or_else(|| AlgebraError::Other("missing Maude stdin".into()))?;
        stdin.write_all(line)?;
        stdin.flush()?;
        Ok(())
    }

    fn read_until_prompt(&mut self) -> Result<Vec<u8>, AlgebraError> {
        let mut buf = Vec::new();
        let mut tmp = [0u8; 4096];
        loop {
            // The prompt can only straddle the boundary between bytes read
            // before this iteration and the newly-appended chunk, so scan
            // only `buf[start..]` (keeping `PROMPT.len()-1` bytes of overlap)
            // instead of re-scanning the whole accumulated buffer each read
            // — O(N) total rather than O(N^2).  Result is identical because
            // `find_subseq` returns the first match and earlier prefixes
            // were already scanned (and rejected) on prior iterations.
            let start = buf.len().saturating_sub(PROMPT.len() - 1);
            let n = self
                .stdout
                .as_mut()
                .ok_or_else(|| AlgebraError::Other("missing Maude stdout".into()))?
                .read(&mut tmp)?;
            if n == 0 {
                return Err(AlgebraError::Other("Maude exited unexpectedly".into()));
            }
            buf.extend_from_slice(&tmp[..n]);
            if let Some(rel) = find_subseq(&buf[start..], PROMPT) {
                // Drop the prompt and everything after it in place; `buf` is
                // local, so truncating it beats copying the reply out.
                buf.truncate(start + rel);
                return Ok(buf);
            }
        }
    }

    pub(super) fn execute_raw(&mut self, cmd: &[u8]) -> Result<Vec<u8>, AlgebraError> {
        // `TAM_DBG_MAUDE_IO=1` — truncated trace (200 chars).
        // `TAM_DBG_MAUDE_IO=full` — full command + response.
        // `TAM_DBG_MAUDE_IO_FILTER=unify` — only dump unify calls
        //   (suppresses set/show/reduce noise).
        let &(trace_enabled, trace_full, ref filter) = maude_io_trace_config();
        // Only materialise the full command string when something will
        // actually read it — i.e. tracing is on, or a non-empty filter
        // needs the `contains` check.  In the common untraced path this
        // skips a heap allocation + byte-for-byte copy of the command.
        let cmd_keep = if trace_enabled || !filter.is_empty() {
            let cmd_str_full: String = cmd.iter().map(|&b| b as char).collect();
            let keep = filter.is_empty() || cmd_str_full.contains(filter.as_str());
            if trace_enabled && keep {
                let cmd_str = if trace_full {
                    cmd_str_full
                } else {
                    cmd_str_full.chars().take(200).collect()
                };
                eprintln!("[maude>] {}", cmd_str.replace('\n', "\\n"));
            }
            keep
        } else {
            true
        };
        self.write_line(cmd)?;
        let result = self.read_until_prompt();
        if trace_enabled && cmd_keep {
            match &result {
                Ok(reply) => {
                    let reply_str_full: String = reply.iter().map(|&b| b as char).collect();
                    let reply_str = if trace_full {
                        reply_str_full
                    } else {
                        reply.iter().take(200).map(|&b| b as char).collect()
                    };
                    eprintln!(
                        "[maude<] {} bytes: {}",
                        reply.len(),
                        reply_str.replace('\n', "\\n")
                    );
                }
                Err(e) => eprintln!("[maude<] ERR: {:?}", e),
            }
        }
        result
    }
}

pub(super) fn spawn_maude(
    maude_path: &str,
) -> Result<(ChildStdin, ChildStdout, Child), AlgebraError> {
    let mut command = Command::new(maude_path);
    tamarin_utils::process::isolate_process_group(&mut command);
    let mut child = command
        .args([
            "-interactive",
            "-no-tecla",
            "-no-banner",
            "-no-wrap",
            "-batch",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| AlgebraError::Spawn(format!("{maude_path}: {e}")))?;
    Ok((
        child.stdin.take().expect("piped stdin"),
        child.stdout.take().expect("piped stdout"),
        child,
    ))
}

/// Reaper for the Maude `Child` handle.  Lives in its own `Arc<Mutex<...>>`
/// separate from the I/O mutex so that a watchdog can kill the
/// subprocess WITHOUT contending with a reader thread that's blocked
/// inside `read_until_prompt` while holding the I/O lock.
pub(super) struct MaudeChildReaper {
    pub(super) child: Option<Child>,
    // Failed exchanges permit a fresh process on the next request. An explicit
    // watchdog kill keeps this handle offline until returned to the pool.
    pub(super) restart: bool,
}

impl MaudeChildReaper {
    pub(super) fn is_running(&mut self) -> std::io::Result<bool> {
        self.child
            .as_mut()
            .map_or(Ok(false), tamarin_utils::process::child_is_running)
    }

    pub(super) fn invalidate(&mut self) {
        if self.child.is_some() {
            self.restart = true;
            self.kill_and_wait();
        }
    }

    pub(super) fn kill_and_wait(&mut self) {
        if let Some(mut c) = self.child.take() {
            tamarin_utils::process::kill_process_group(&mut c);
            let _ = c.wait();
        }
    }
}

impl Drop for MaudeChildReaper {
    fn drop(&mut self) {
        // Reap the Maude subprocess on handle drop.  `Child::drop`
        // alone DETACHES the process (the rust stdlib's std::process
        // does not kill on drop), leaking zombies.
        self.kill_and_wait();
    }
}

fn find_subseq(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || haystack.len() < needle.len() {
        return None;
    }
    haystack.windows(needle.len()).position(|w| w == needle)
}

/// A balanced term keeps Maude's parser stack logarithmic in the number of
/// names being registered. Every MSG module declares cons : TOP TOP -> TOP.
fn name_order_command(start: u64, end: u64) -> String {
    use std::fmt::Write;
    fn tree(start: u64, end: u64, out: &mut String) {
        if end - start == 1 {
            write!(out, "x{start}:Msg").unwrap();
        } else {
            let mid = start + (end - start) / 2;
            out.push_str("cons(");
            tree(start, mid, out);
            out.push(',');
            tree(mid, end, out);
            out.push(')');
        }
    }
    debug_assert!(start < end);
    let mut cmd = String::from("parse in MSG : ");
    tree(start, end, &mut cmd);
    cmd.push_str(" .\n");
    cmd
}

fn check_name_registration(reply: &[u8]) -> Result<(), AlgebraError> {
    // Maude reports rejected commands without failing the pipe exchange.
    // Never publish a watermark unless it actually parsed the term.
    if reply.starts_with(b"TOP: cons(")
        || reply.starts_with(b"[TOP]: cons(")
        || reply.starts_with(b"Msg: x")
    {
        Ok(())
    } else {
        Err(AlgebraError::Other(format!(
            "Maude rejected variable name registration: {}",
            String::from_utf8_lossy(reply)
        )))
    }
}
