# Recursive review of the reader and publication proofs

The [source comparison](comparison.json) independently matched both
planners against the union of the four [compiler origins](origin-plans.log).
It checks the earlier 174 and 180 targets, including their source hashes,
order and imports. The [last build](../agua-worker-first-miss-build-v7/README.md)
adds nine worker and six x64 targets beyond the previous audit.

The [regression run](tests.log) passed 84 tests. Run the reviewed
`rocq_joint_review.py` with the pinned Python, `-B` and one of
`--origins`, `--start` or `--finish` followed by

```
agua-worker-first-miss-audit-v1 44545982250a52006e951a21c6fb17b187cd6522861eda88f27b251af8cc281c
```

These phases check the compiler assignments, live kernel request and
terminal result respectively. The [manifest](origins.json) pins all
7,721 modules and 195 targets. One recursive invocation checks shared
dependencies together. The limits remain 21,600 seconds, 14 GiB group
RSS and a 7 GiB reserve. This plan gives no kernel or correspondence
result. `proof_acceptance=false` and `full_port_complete=false`.
