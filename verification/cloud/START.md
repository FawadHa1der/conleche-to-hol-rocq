# Start the Linux continuation

Use the existing isolated checkout at `/workspace/conleche-to-hol-rocq`.
Do not create a Git worktree unless the user explicitly requests one. Preserve
existing edits, generated evidence, local commits, and historical manifests.

Read `verification/cloud/CONTINUE.md`, `verification/CLOUD_HANDOFF.json`,
`verification/STATUS.md`, and `verification/RESULTS.json` first. This continuation
started at `385e64f150e4ddb0a415c9cd060a5988fcdbda72` on
`complete-upstream-port`. Inspect the current branch and changes before work;
do not reset to that starting revision.

Then read `verification/cloud/PROGRESS.md` for current Cloud receipts, completed
replays, pending work, and limitations. It supplements the immutable handoff;
it does not replace the detailed completion obligations or kernel audits.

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

The two source projects intentionally need different Lean versions. Read
`verification/cloud/NATIVE_WORKFLOW.md`; install the isolated native tools with
`python3 verification/cloud/install-native-tools.py`, then source
`verification/cloud/activate-native-tools.sh conleche` or `conagua` explicitly.
The bundled Clang wrapper selects its verified header directory and supports
C23 `#embed`. The Lean smoke checks and committed native checker `make check`
have passed; full Lean project builds, regeneration and end-to-end formal
correspondences remain separate work. Do not run those builds concurrently
with a compiler, kernel checker, or HOL replay.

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

The saved repository mapping still names `main`; local continuation commits
have not been pushed. Do not reset this checkout or claim that a fresh clone
restores unpublished progress. Environment draft saving is distinct from
publication, and a new-task restore of this configuration has not been tested.
