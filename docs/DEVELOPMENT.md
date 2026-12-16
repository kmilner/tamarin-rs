# Build and development guide

[Back to README](../README.md)

Commands below run from the repository root.

## Building

Building requires Rust 1.96 or later, Node.js (22.12+ or 24+), npm, Git, and Bash.
The default installation workflow also uses Make.
Graphviz (`dot`, or `--with-dot=/path/to/dot`)
is needed for server-rendered SVG graphs; interactive graphs render in the browser.

### The Lean algebra library (default)

The Cargo feature `lean-unification` is on by default. It builds the proved
Lean algebra library ([tamarin-algebra](https://github.com/kmilner/tamarin-algebra),
the Git dependency `tamarin-algebra-sys` pinned in
`crates/tamarin-term/Cargo.toml`) from source and links it into the binary,
which then runs on the `native` algebra backend unless `--algebra-backend`
names another (README, "Algebra backends"). Its build script needs:

- x86_64 GNU/Linux (other targets fail in the build script; use
  `--no-default-features` there);
- [elan](https://github.com/leanprover/elan) with `lake` on `PATH`
  (`TAMARIN_LAKE=/path/to/lake` selects another Lake). elan downloads the
  Lean toolchain that the library's `lean/lean-toolchain` names
  (`leanprover/lean4:v4.36.0` at the pinned revision) the first time Lake
  runs, which needs network access;
- a C compiler, Git and GNU binutils (`ar`, `nm`, `objcopy`).

The first build elaborates the library's proofs and runs its export audit
before it links the runtime: about five minutes on a 24-core x86_64 machine
(4 min 56 s measured for `cargo build --profile ci -p tamarin-algebra-sys`),
on top of the Rust build. Each Cargo profile (`dev`, `release`, `ci`) and
`cargo check`/`cargo clippy` keep their own copy in their output directory,
so the first build of each pays this once; later builds reuse it.
`TAMARIN_ALGEBRA_SKIP_PROOFS=1` builds the runtime without checking the
proofs, for experiments only: `--version` then says `PROOFS NOT CHECKED` and
the backend gate refuses the binary.

To build without the Lean library, pass `--no-default-features` to Cargo
(`make install CARGO_FLAGS=--no-default-features`). That binary runs only
`--algebra-backend=maude`, which is also its default.

Maude is needed for `--algebra-backend=maude` (the default of a build
without the feature), for the installation self-test `tamarin-rs test`
(which runs on Maude unless a backend is named), and for the parity tests
and gates, which compare with the Haskell prover on Maude. A default build
proves and serves theories without it. You can run `--parse-only` without
either.

`make` builds an optimized prover; `make install` also installs it:

```bash
make install                          # release build (including GUI), then install
~/.local/bin/tamarin-rs interactive /path/to/theories
```

This lets Cargo initialize missing sources and compile the frontend, then
installs only `~/.local/bin/tamarin-rs`. All GUI assets are embedded in the
binary, so it works from any directory and can be copied without the checkout,
Node.js, npm, or asset files. The Lean library is linked statically; Maude and
Graphviz remain external tools.
Add `~/.local/bin` to your `PATH` to invoke `tamarin-rs` by name.

Use `make install PREFIX=/custom/prefix` to change the installation directory.
`make` (or `make build`) builds without installing; `make debug` builds an
unoptimized binary in `target/debug/`. `make check` runs formatting and
Clippy (with the default features and with `--no-default-features`); `make
test` runs the Rust suite with the optimized `ci` profile. `CARGO_FLAGS`
passes further Cargo flags to the build, install and test targets, for
example `make install CARGO_FLAGS=--no-default-features`.
`CARGO_TARGET_DIR=/path/to/build` selects the output directory for Make's Cargo
commands and its standalone frontend target.
Installation uses the executable path reported by Cargo, including when a build
target is selected through `CARGO_BUILD_TARGET` or Cargo's `build.target` setting.

To build without Make or installation:

```bash
cargo build --release                 # builds and embeds GUI → target/release/tamarin-rs
```

Cargo initializes the `tamarin-prover` submodule if it is missing, compiles the
frontend with npm, and embeds its output automatically. Existing submodule
checkouts are left untouched. The first build needs network access to fetch
missing sources and npm packages. It rebuilds the GUI when its sources,
configuration, or dependency lockfile change; an unchanged build reuses the
existing output. Generated files live
inside Cargo's build output directory, including when `CARGO_TARGET_DIR` is
set, leaving the submodule pristine. No separate GUI build is needed after
`cargo clean`. The release profile uses `lto = "fat"` and `codegen-units = 1`.

Use `tamarin-rs --version` to identify a build: it reports the seven-character
Git hash (`-dirty` for local edits) and the upstream Tamarin compatibility
version. `-V` prints only the Rust build identity. This metadata is embedded at
build time and survives moving the binary; builds without Git metadata report
`unknown`.

The submodule supplies the embedded GUI and intruder variants at build time,
and the example corpus at test time. `scripts/bump_submodule.sh`
automates updating its pin, checking patches, and rebuilding the oracle;
`--check` changes nothing.

## Frontend development

`make frontend` or `./setup.sh gui` builds a standalone frontend in
`target/gui/frontend/dist` for development. The Make target honors
`CARGO_TARGET_DIR`. These commands are optional: Cargo builds its own embedded
copy in its output directory. `make setup` explicitly initializes or updates
the submodule to the repository's pinned revision.

`--data-dir=/path/to/data` explicitly replaces the embedded assets for frontend
development. This directory must contain a complete GUI, with graph modules
either in `data/js` and `data/css` or a sibling `frontend/dist` directory.
An incomplete override is reported at startup. Normal use requires no
`--data-dir` option.

## Haskell oracle

Building the Haskell oracle is needed only for the parity gates, not for the
Rust build itself:

```
./setup.sh testing                   # branch's oracle → tamarin-prover-testing/
```

This materialises a git worktree of the pinned commit at
`tamarin-prover-testing/`, applies the files in `patches/series` there (the
submodule itself stays untouched), and builds it with stack. When needed, the
testing worktree is reset to the current branch's pin; ignored `.stack-work/`
artifacts remain as the compiler cache. The parity scripts discover that
binary automatically; `HS_PATH=<binary>` overrides, and byte-identical copies
are verified against setup's fixed `.stack-work/` attestation.

## Repository layout

```
crates/            the Rust port (crate breakdown below)
scripts/           GUI build and browser tests, parity gates, benchmarks, and triage
tests/             wellformedness fixture corpus
patches/
  series                       ordered list of one Haskell patch per tracked PR
  tamarin-prover-pr-*.patch    patches applied to the testing oracle
tamarin-prover/    upstream submodule, pinned to a known-good commit and kept
                   PRISTINE — holds the canonical Haskell sources, the
                   examples/ corpus, and the web data/ assets
tamarin-prover-testing/   (untracked; created by ./setup.sh testing) oracle
                   copy of the prover, built as the byte-parity oracle
target/            Rust build output (release binary under target/release/)
                   Cargo also builds and embeds the frontend under its build/ output
```

## Crate layout

The workspace crates under `crates/` (`tamarin-prover/` here is the binary
crate, distinct from the `tamarin-prover/` submodule at the repository root):

```
tamarin-build/          shared build-time initialization of the upstream submodule
tamarin-utils/          fresh-name state, pretty-printer, DAG/dot helpers, small util types
tamarin-term/           Term/LTerm/LNTerm, MaudeSig, Maude IPC, normalisation
tamarin-parser/         .spthy AST + lexer + parser + #include resolver
tamarin-theory/         elaborator, wellformedness, constraint system, solver, simplify, sources, replay
tamarin-sapic/          SAPiC process: frontend — translation to multiset-rewrite rules
tamarin-accountability/ accountability frontend — case tests → VC lemmas
tamarin-test-support/   shared test helpers for Maude, Graphviz, corpus paths and oracle identity
tamarin-server/         interactive HTTP server (Axum)
tamarin-prover/         the binary: CLI parser + run dispatch
```

## Testing

The default feature `lean-unification` links the Lean algebra library (see
[Building](#the-lean-algebra-library-default)); every crate that depends on
`tamarin-term` has it as a default feature, so `cargo test` of the workspace
or of one crate runs the Lean-backend tests, and `--no-default-features`
runs the suite of the Maude-only build, where those tests compile to nothing
or check only that the backend is refused. CI runs both. Select
`--algebra-backend=maude|native|proved-only` at runtime; without it a
default build runs on `native`, and a build without the feature on `maude`.
Run the no-process API checks with `cargo test -p tamarin-term --test
proved_only_backend`. [Solver and proof gate](https://github.com/kmilner/tamarin-algebra)

For local solver changes with a sibling checkout, run this from the workspace root:

```sh
cargo --config 'patch."https://github.com/kmilner/tamarin-algebra.git".tamarin-algebra-sys.path="../tamarin-algebra"' test -p tamarin-term --test proved_only_backend
```

Cargo records a local patch in `Cargo.lock`. Keep that change local. For a shared
update, push the solver commit, update the Git revision in `tamarin-term`, and
commit the lockfile resolved with the patch removed.

`make check` runs formatting and workspace Clippy. `make test` runs the Rust
suites, including the server's asset and graph route tests. CI also runs a
Chromium test that copies only the binary to a temporary installation and
checks page loading and graph rendering from an unrelated working directory.

The two headline parity tests compare against
the branch's Haskell oracle and automatically fill/reuse its caches:

```bash
./setup.sh testing
cargo build --release -p tamarin-prover
scripts/test.sh proof
scripts/test.sh web
```

Use `scripts/test.sh all` to run both sequentially. Start with the
[corpus quick-start](../scripts/README.md) for cache generation, results and
resource settings; [TESTING.md](../TESTING.md) covers prerequisites, certification
and debugging.
