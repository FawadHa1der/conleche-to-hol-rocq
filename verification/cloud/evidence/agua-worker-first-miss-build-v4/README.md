# Reply status checked and worker admission refused

The [proof comparison](comparison.json) covers two bodies. The diagnostic
[status draft](../x64-reply-status-focus-v2/README.md) was recompiled
in the ordinary 6,791-module selection. The compiler checked it in
1.279 seconds. The next module, X64ReplyFinish, failed at line 119
with a Z literal supplied for a natural index. Nineteen modules were
blocked. The worker attempt at position 6,775 was refused before
execution. Its receipt records 11,668,545,536 bytes of measured headroom
against the 11,811,160,064 required by the compiler cap and reserve.
The last 17 planned positions include that refused command.

The [driver exit](driver-exit.json) and [repeated archive rejection](rejection-repeat.stderr)
are preserved. The compact packer does not support the final receipt
without a running command log. Its first empty output is retained.
No synthetic receipt or log was added. The [replacement archive](build.tar.zst.sha256)
covers the whole non-object tree. The [new object](new-compiler-outputs.tar.gz.sha256)
was captured separately. Both tar comparisons against the build passed.
For the 6,753 other objects use the exact v3 copies with their marker
digests. The [inspection](inspection.log) checks all source and object
hashes, all eight receipts, their evidence, inputs and outputs and the
refusal. The [origin check](check-origins.log) verified 6,754 successful
compiles. None of the unvisited modules are credited here.

From the repository root at this revision, rerun [inspect.py](inspect.py)
with the pinned Python and `-B`. Keep the v3 and v4 builds available.
The full target list and reports are still pending. This was compile only.
`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
