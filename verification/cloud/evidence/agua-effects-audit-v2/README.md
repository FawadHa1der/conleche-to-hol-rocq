# Second admission for the 94-target recursive check

The [original attempt](../agua-effects-audit-v1/README.md) stopped
before kernel admission. The [plan](selected.json), [delta](delta.json),
both inspector files, two original compiler sources and their order
are unchanged. Use the original plan reconstruction instructions with
`agua-effects-audit-v2` as the destination directory. The retry reads
the original compiles independently of the refused attempt.

Before launch, a [read-only cache release](idle-cache.json) advised
Linux that idle file pages could be reclaimed. This included small
proof files and historical verification logs. Cgroup usage fell from
12,567,846,912 to 3,550,113,792 bytes with no content changes.
The [preflight](preflight.json) found 30,596,329,472 bytes of effective
headroom. After the [driver](launch-tool-return.json) verified the
compiler inputs, the kernel had 25,549,168,640 bytes available. The
14 GiB RSS limit, 7 GiB reserve, six-hour deadline and 0.1 second
sampling interval are unchanged.

The [input review](inspect-start.log) confirmed the exact 14,072
inputs, including the original 6,868 and 164 compiler assignments.
The recursive checker must still visit all 7,032 project modules.
The [checkpoints](progress/index.jsonl) contain only newly appended
data. Run `python3 -B progress/check.py` in this directory to verify
all saved prefixes. These are progress records and carry no kernel
credit. `full_port_complete=false`.

## Recovered running processes

The [tool session](session-lost.json) was lost after launch. The
[original driver and kernel](surviving-processes.json) both survived
and the kernel remained a child of the driver. The [observation](orphan.py)
checks the actual processes, Linux start ticks, executables, commands,
working directories, stdout files and first kernel sample against
the pinned request. It neither resumes nor restarts the proof.

The [recovery review](check_orphan.py) requires a second observation
of that same driver's retained Linux exit status, its final output,
the result and kernel receipt. The normal [finish review](inspect-finish.py)
still checks the command, inputs, samples, visits and assumption report.
A live observation gives no proof credit. There is no terminal tool
return for the original session.

## Recursive result

The [completed kernel](inspect-kernel.log) passed all 94 targets with
7,032 project modules and 94,739 direct imports in 6,620.888 seconds.
The [kernel receipt](kernel-receipt.json) and the [retained Linux exit
status](driver-exit.json) both give exit code zero. The second
observation matches the original process, its startup identity, the
completed driver log, result and receipt. The missing terminal tool
return remains recorded. No replacement kernel was launched.

The [independent finish check](inspect-finish.log) verified all 14,072
inputs and 61,901 samples. Each project library appeared exactly once.
The [11 saved prefixes](inspect-prefixes.log) matched the completed
run and the four [assumption categories](kernel-summary.txt) were empty.
Peak sampled group RSS was 11,711,905,792 bytes and minimum headroom
was 16,155,021,312 bytes. The [compiler origin pass](check-origins.log)
hashed 87,946 files and matched all 7,032 original successful compiles.
The [build archive](build.tar.gz) excludes the reproducible .vo copies.
It was compared to the live build. Check the [SHA-256](build.tar.gz.sha256)
from the repository root.

The new coverage includes the ordered worker effects, the two
table-backed memo sites and 98 numeric x64 instructions from the miss
through the parent return. It retains placement and execution premises,
the unresolved expression and inference cases and the wider worker,
installation and service obligations. The newer [parameter and reader
drafts](../agua-worker-joint-params-v1/README.md) are outside this
result. Full correspondence and the final project audits remain open.
`full_port_complete=false`.
