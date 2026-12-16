# Faster file resolution for compiler receipts

The verifier visits the same original dependency and evidence files on
selection and again at the end of a run. On Linux it now checks whether
the kernel resolves an open file descriptor to the exact requested
absolute path. An alias, deleted path, unsupported operation or differing
spelling falls back to strict canonical resolution. No open descriptor
is retained. All hash comparisons, receipt checks, source comparisons,
producer identities and the final recheck remain in place. Dependency
object path strings are built once for both checks.

The [timings](benchmark.log) use the ordered worker v3 plan with its
original origin order. A is the [baseline](inputs.sha256) at commit
`70b3cb0b5` and B is the candidate from the same file. The four trials
used B, A, A, B on this Cloud machine with the recursive checker running.
Mean forecast time was 10.883 seconds for A and 10.020 seconds for B,
about 8% lower in this sample. This measures receipt selection. It says
nothing about compiler or kernel execution time.

The [comparison](compare.py) asserts equality of the complete detailed
forecasts, resolved path maps and 72,511 tracked file hashes. It rechecks
the toolchain inventory and plan at the end. For reproduction it expects
the baseline repository and a candidate copy of the Cloud helpers first
on PYTHONPATH. The [initial tests](trial-tests.log) include altered logs,
file deletion, changed symlink targets, descriptor cleanup, missing procfs
and parent traversal through an alias.

The [repository suite](suite.log) passed all 154 tests after the change,
including the compact plan, recovery and diagnostic archive checks.
