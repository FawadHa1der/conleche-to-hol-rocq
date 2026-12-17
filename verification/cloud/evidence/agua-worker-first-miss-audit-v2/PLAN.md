# Recursive review of the reader and publication proofs

The [first attempt](../agua-worker-first-miss-audit-v1/README.md)
stopped at the live memory reserve. The [control comparison](relocation.log)
checks the change to the driver, its identity digest and the five relocated
helper paths. It checks all other specification fields for exact equality
after relocation.

After the pre-kernel validation the driver releases parsed compiler
records and asks Linux to reclaim clean pages from completed origin
reads. The compiler inputs stay on disk. It retains the full hash and
path maps and performs the same content and resolution checks after
the kernel returns. The file-cache hint is optional and cannot affect
whether an input passes verification. Regression tests exercise log
and object mutations, path changes, and unavailable cache advice.

The [source comparison](comparison.json) independently matched both
planners against the union of the four [compiler origins](origin-plans.log).
It checks the earlier 174 and 180 targets, including their source hashes,
order and imports. The [last build](../agua-worker-first-miss-build-v7/README.md)
adds nine worker and six x64 targets beyond the previous audit.

The [regression run](tests.log) passed 87 tests. Run the reviewed
`rocq_joint_review.py` with the pinned Python, `-B` and one of
`--origins`, `--start` or `--finish` followed by

```
agua-worker-first-miss-audit-v2 5d2045f47baf2387c5e13abe2ada7d85414ac4b9966f3ca038215c9fb9c9d954
```

These phases check the compiler assignments, live kernel request and
terminal result respectively. The [manifest](origins.json) pins all
7,721 modules and 195 targets. One recursive invocation checks shared
dependencies together. The limits remain 21,600 seconds, 14 GiB group
RSS and a 7 GiB reserve. This plan gives no kernel or correspondence
result. `proof_acceptance=false` and `full_port_complete=false`.
