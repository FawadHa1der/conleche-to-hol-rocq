# Mapped first traversal and ROM rule publication

Both [planners](comparison.json) agreed on 80 targets, 6,791 modules and
98,409 direct imports. The only edit since [v6](../agua-worker-first-miss-build-v6/README.md)
was inside the row proofs. The full build compiled the row and resolution
from source. The [origin review](check-origins.log) verified these and
6,789 prior compiles with no missing successes. See the [compared
archive](verify.json) and the [separate outputs](new-compiler-outputs.tar.gz.sha256).

The [compiler report check](coverage.json) matched all 30 commands and
2,249 distinct names in 394 source files. The extension adds 128 worker
and 406 x64 names. From the repository root, run the pinned Python with
`-B verification/cloud/evidence/agua-worker-first-miss-build-v7/reports.py --finish agua-worker-first-miss-build-v7`
against the preserved native builds.

AguaLPendingRuleRomResolved proves the ROM rows and headers used by
the publisher. Its preservation theorem takes a reached call site,
argument evaluation, a successful env_push and initial Live and Published
facts. It returns both invariants on the resulting heap. Establishing
those preconditions throughout the worker remains open.

The [mapped reader result](../x64-reply-trace-v4/README.md) retains its
ABI, bounds, pin prefix and mapping conditions. Uniqueness of the endpoint
still requires the initially unmapped return target.

This is compiler evidence. The [joint selection](../agua-worker-first-miss-audit-v1/comparison.json)
covers 195 roots. Its recursive result must be checked separately.
`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
