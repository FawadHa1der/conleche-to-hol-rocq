The second native con-leche auditor is a separately named revision of the
preserved first candidate. Neither candidate has audited the actual build yet.

Run the reviewed source entry point with `python3 -I -B`, the coordinator's
completed canonical `receipt.json` path and SHA256 anchor, and a fresh report
path. The preserved evidence copy is a source snapshot, not an alternate entry
point. The coordinator must schedule the roughly 3 GiB tool-distribution read
and all build-output reads after the build has finished.

This revision prevents trace fields from overriding warning classification,
disables helper-import bytecode writes, binds the selected receipt to the exact
planned evidence root and helper-validated `receipt.json`, and checks the full
raw request policy. It recomputes headroom from each recorded host/cgroup sample,
rejects missing hierarchies or malformed primitive values, checks consistent
visible paths, orders sample times within the completed elapsed time, and rejects
any intermediate or final OOM counter change. Receipt and phase schema, child
exit code, and warning flags have strict primitive types.

The audit retains all prior source/tool/target/trace/freshness/artifact checks.
It permits only the frozen worker's hardened read-only Git probes. It does not
launch compilers, proof tools or lock-taking runners. Warnings remain pending
human review; build integrity alone never changes port proof acceptance or
`full_port_complete`.
