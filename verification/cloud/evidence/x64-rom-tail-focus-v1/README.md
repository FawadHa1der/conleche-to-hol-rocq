# Single-file diagnostic for the ROM tail

Test the [R14 projection](X64RomVectorTail.v) against the intact
[seventh compiler trial](../x64-rom-pair-report-v7/README.md).
The new auxiliary lemma states the effect of namesRelease on any
machine state. The caller specializes it before applying the unsigned
decrement theorem. All exported statements and imports are unchanged.

The [runner](../../rocq_focus.py) accepts a previously failed target
from a pinned diagnostic with verified imports. It checks the original
failure receipt and resource limits, source plan and pins, compiler
identity, dependency objects, original successful receipts and installed
toolchain. It gives coqdep and coqc read access to that origin via
`-R`. Both commands hash every available origin object in their input
map. A fresh directory holds the revised source, command evidence,
controls and any output. No copied dependency tree is required.
The [monitor](../../rocq_focus_exit.py) uses the frozen Linux waitpid
code. The [offline checks](tests-final.log) include object substitution,
missing imports, changed dependency paths and duplicate arguments.

Keep the entire seventh trial for this diagnostic. Never use a focus
directory as a compiler origin. It issues no incremental identity,
success markers or kernel result. After a successful trial, transfer
the exact source to a full build and retain both grouped reports.

`proof_acceptance=false`, `full_port_complete=false`.

## Diagnostic result

The [verified run](verified.log) authenticated 1,691 objects and
22,763 files in the compiler lineage. Both commands passed. Rocq
compiled the revised tail in 3.502 seconds with peak sampled RSS
824,766,464 bytes. The [allocated space](space.log) was about 1.3 MiB
for the trial and 189 MiB for its full origin. The [archive](build.tar.zst.sha256)
was compared against the working tree. The same proof source is used
in the [eighth full selection](../x64-rom-pair-report-v8/README.md).

No kernel or correspondence credit.
