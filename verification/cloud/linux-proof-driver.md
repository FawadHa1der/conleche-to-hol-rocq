# Linux proof execution and fresh Rocq rebuild

These new drivers preserve the historical Darwin recipes and receipts. They do
not advance accepted counts or set `full_port_complete=true`. Command success,
fresh compilation, recursive kernel checking and source correspondence remain
separate claims.

`linux_job.py` runs one command under the shared exclusive lock
`/workspace/.proof-linux/proof.lock`. It snapshots inputs, executable identity,
output absence and resource policy, then preserves request, admission, sampled
memory/process data, command output and terminal receipt in a unique directory.
A missing input, changed input, missing/stale output, nonzero exit, monitor
failure, OOM event, escaped process group or resource violation fails closed.
Successful receipts explicitly retain `proof_acceptance=false`.

The Linux policy uses the minimum of `/proc/meminfo` MemAvailable and each
visible cgroup v2 ancestor's `memory.max`/`memory.high` minus `memory.current`.
Charged cache is not added back. Cgroup namespace boundaries can hide ancestors;
that limitation is recorded. This is a new Linux policy, not a reinterpretation
of the frozen Mac literal-free/pressure-percentage guards. `rocq_fresh.py` uses a
7 GiB live reserve on this measured 32 GiB container and requires reserve plus
job RSS cap before admission. Its prerequisite defaults are 300 seconds/4 GiB;
its recursive audit defaults are 3600 seconds/16 GiB. The seven pending push and
writer targets retain their historical 45-second/384-MiB caps. Generic runner
unit tests use a 2 GiB reserve, which is not the configured real Rocq policy.
Monitoring is sampled; it is not a reservation or hard per-process cgroup cap.

The supervisor keeps the leader unreaped with `waitid(WNOWAIT)`, acts as a child
subreaper, detects escaped descendants and signals verified process identities
through pidfds. It retains the shared lock until no live owned workers remain.
Callers must not launch unrelated subprocesses concurrently in the runner's
process. Existing child processes cause refusal. Every failed attempt remains
available; successful artifacts alone cannot erase a failure.

`rocq_dependencies.py` produces a provisional, source-hashed plan. Every local
requirement in the supported source syntax is traversed; unsupported directives,
missing modules, conflicting duplicates and cycles fail. Identical copies of a
generated source are permitted, preferring the repository copy. The fresh
compiler driver separately invokes real `coqdep` for both topological order and
exact local dependency adjacency before compilation.

Current plans are `push-linux-dependencies.json` (621 modules, four pending
push targets) and `writer-linux-dependencies.json` (842 modules, three pending
writer targets). Every prerequisite hash matches accepted5684. Six pending
targets match their historical source checkpoints; InternSlices matches the
archived, uncompiled second-source spacing repair. The combined plan `push-writer-linux-dependencies-v2.json` contains 879 modules
(872 accepted prerequisites and seven pending targets), sharing 584 prerequisites
between the two groups. Standalone plans remain available if either group needs
a separate replay. No historical object is reused. Writer generated prerequisites are recovered under
`/workspace/.proof-native/linux-generated` with separate source-generation
receipts.

After the exact toolchain is installed and its exclusive build lock released:

```sh
python3 verification/cloud/rocq_fresh.py \
  --plan verification/cloud/push-linux-dependencies.json \
  --prefix /workspace/.proof-native/opam/conleche-linux \
  --build /workspace/.proof-native/linux-push-firstcheck
```

For the writer plan add
`--source-root /workspace/.proof-native/linux-generated` and use a different
fresh build directory. Explicit alternative targets can be planned with
`rocq_dependencies.py --target Module --extra-root /absolute/source/directory
--output /new/plan.json`. New source pins must be explicitly supplied for review;
they cannot silently override historical accepted/pending source identities.

`rocq_fresh.py` pins all installed prefix `bin` and `lib` files, normalizes known
runtime library variables, rejects unsupported ambient search/OCaml overrides,
and checks Rocq 9.2/OCaml 5.4.1 plus `coqc -where`. It copies source files into a
new build directory and compiles serially with `-q`. Resume requires the same
source plan, driver, runner, imported dependency-helper hash and complete
toolchain/library inventory, plus
successful receipts linked to each exact command/input/output. Partial failed
outputs are preserved in separate directories and never reused.

Immediately before `coqchk -silent -o`, every compiled source/object and receipt
is revalidated along with the full toolchain. The recursive target check must
return zero and contain exactly one context summary with exactly one empty line
for each of the four unsafe-assumption categories. The final source/toolchain
inventory is revalidated again. This yields a kernel-check result requiring
independent source/correspondence review; it is not end-to-end completion.

The dependency helper is fingerprinted before import, checked after import,
recorded in build/result identity, and rechecked before and after every command.
A change refuses execution or the resulting claim and requires a new reviewed
build identity. The original X64Words pilot and its previous driver snapshot
remain separate evidence.

Synthetic validation: 18 runner tests and 22 fresh-driver guard tests passed.
The first runner test run exposed a `/proc` process-disappearance race; its
failure log is preserved along with the corrected run. Independent review also
caught a worker-survival bug in the initial implementation; its reproduction and
corrected lifecycle regressions are preserved under
`evidence/runner-review-initial` and `evidence/runner-review-final`.
