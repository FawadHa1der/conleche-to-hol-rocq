# Start the Linux continuation

Use the existing isolated checkout at `/workspace/conleche-to-hol-rocq`.
Do not create a Git worktree unless the user explicitly requests one. Preserve
existing edits, generated evidence, local commits, and historical manifests.

Read `verification/cloud/CONTINUE.md`, `verification/CLOUD_HANDOFF.json`,
`verification/STATUS.md`, and `verification/RESULTS.json` first. This continuation
started at `385e64f150e4ddb0a415c9cd060a5988fcdbda72` on
`complete-upstream-port`. Inspect the current branch and changes before work;
do not reset to that starting revision.

Measure `/proc/meminfo`, the actual process cgroup memory limits and usage,
`cpu.max`, and free disk space before builds. The initial Cloud machine had a
32 GiB memory limit and a four-core CPU quota; future instances must be measured
again. Do not infer memory from the machine label or old measurements.

The exact upstream siblings are dependencies prepared by
`python3 verification/cloud/workspace.py --clone-upstreams`. The helper refuses
to overwrite mismatched checkouts. Standalone con-leche and the con-agua
vendored con-leche pin are intentionally different.

From the repository root, `bash verification/cloud/install-linux.sh` installs
the pinned tools under the sibling `.proof-native` directory, retaining attempt
logs. Read the latest installation receipt before relying on readiness: an
interrupted or failed install does not establish a usable proof environment.
Activate with `source verification/cloud/activate-linux.sh`, then check
`ocamlc -version`, `coqc --version`, `coqchk --version`, and `camlp5r -v` against
the handoff. Do not substitute distro versions or current source HEADs for the
pinned versions, or reuse historical macOS objects as Linux proof evidence.

Run one real compiler, kernel checker, or HOL job at a time. Use the independently
reviewed Linux job runner and its shared proof lock; preserve unsuccessful
attempts and admission refusals. Process exit zero alone is not proof acceptance.
Fresh sources, objects, dependencies, toolchain identity, theorem assumptions,
and the independent kernel/audit result must all be accounted for.

There are no application servers to restart. Do not assume any proof process
survives publication or a new task. Inspect receipts and live process identities
before resuming work; never fabricate a receipt for an interrupted command.

`verify_all.sh --proofs-only` is only the configured replay. Keep the failing
full-completion gate and `full_port_complete=false` until every required
definition-level correspondence, actual x64 endpoint, and final recursive audit
passes. Commit coherent, independently reviewed progress and record remaining
gaps explicitly.
