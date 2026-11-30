# Prover stdout contains the theory, its trailing reports, then a run summary.
# Formal comments can quote any of their lines, including a column-zero end.
function prev_nonblank(i) { while (i > 0 && line[i] == "") i--; return i }

function comment_start(i, header,    j) {
    if (line[i] != "*/") return 0
    for (j = i - 1; j > 0 && line[j] != "/*"; j--) {}
    return j && line[j + 1] == header ? j : 0
}

function mark_trailer(end_line,    stop, start, i) {
    stop = prev_nonblank(end_line - 1)
    start = comment_start(stop, "Generated from:")
    if (start) {
        for (i = start; i <= stop; i++) {
            if (slice == "theory" || line[i] ~ /^(Git revision:|Compiled at:)/) omit[i] = 1
        }
        stop = prev_nonblank(start - 1)
    }
    start = comment_start(stop, "WARNING: the following wellformedness checks failed!")
    if (line[stop] == "/* All wellformedness checks were successful. */") start = stop
    if (start) for (i = start; i <= stop; i++) {
        if (slice == "theory") omit[i] = 1
        if (i != start || i == stop) wf[i] = 1
    }
}

{ line[NR] = $0 }
/^theory / && !first { first = NR }
$0 == "end" { last = NR }
$0 == "summary of summaries:" { summary = NR }

END {
    if (summary > last) for (i = summary + 1; i <= NR; i++) {
        if (line[i] ~ /^analyzed:/) documents++
        if (line[i] ~ /^[[:space:]]*(analyzed:|processing time:)/) omit[i] = 1
    }

    mark_trailer(last)
    # Multiple-file loads print adjacent theories and one summary per input.
    # Keep ambiguous boundaries (a formal comment can quote a whole theory).
    if (documents > 1) {
        for (i = first + 1; i < last; i++)
            if (line[i] ~ /^theory / && line[i-1] == "end") previous[++count] = i - 1
        if (count == documents - 1)
            for (i = 1; i <= count; i++) mark_trailer(previous[i])
    }

    for (i = 1; i <= NR; i++) {
        if (slice == "wf") { if (i in wf) print line[i] }
        else if (slice == "summary") { if (summary > last && i >= summary) print line[i] }
        else if (!(i in omit) && (slice != "theory" || (first && first <= i && i <= last))) print line[i]
    }
}
