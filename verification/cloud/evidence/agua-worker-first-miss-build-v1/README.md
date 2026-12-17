# First reader traversal, external returns and worker publication

The [source comparison](comparison.json) selected 80 compiler targets
and 6,791 modules with 98,409 direct imports. The targeted planner took
0.6922 seconds and the full planner took 8.0556 seconds. The 6,703
predecessor modules and the 31 additional prerequisites match the
[completed audit](../agua-worker-presize-audit-v3/README.md). The
[preview](reports-preview.json) covers 2,249 proposed proof names in
394 source files, including 406 new x64 and 128 new worker names.
The two static checks compared [970 bytes](reader-check.log) and
[212 bytes](reply-check.log) with linked rows, opcodes and targets.

The first [monitored run](driver-exit.json) failed. Of 6,791 modules,
6,734 were reused, 25 newly compiled, three failed and 29 were
blocked. The [origin check](check-origins.log) verified 6,759 successes.
The [partial report check](partial.json) verified 25 closed reports for
1,788 names including the exact 20 inherited records. The combined
x64 command had no result in this run. The diagnostic archive
[compared](verify.json) against the live build, and the separate
[new compiler outputs](new-compiler-outputs.tar.gz.sha256) were checked.

The 300-second limits were reached in paired_nanon_find_miss and
upper_zeros. The worker proof `entered` used the caller state where
the callee starts with initialized locals. The [next comparison](../agua-worker-first-miss-build-v2/compare.py)
retains all three original source files and compares the statements
and imports against the proposed fixes.

The new successful compiles include X64ReaderInputs, which derives
the image and placement clauses from one mapped checker text and its
separation, under the physical call, pin prefix, address and size
conditions. The 87,922-byte setup window required 1.138 seconds of
VM computation and 0.306 seconds to close. The remaining x64 path,
worker proof and their recursive audit are open.

The prior [kernel result](../agua-worker-presize-audit-v3/README.md)
is unchanged. The 195-root union here is a source projection.
`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
