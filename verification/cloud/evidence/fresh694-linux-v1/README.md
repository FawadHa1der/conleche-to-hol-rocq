# Persistent name-string promotion, Linux replay

The build in `linux-fresh694-v1` completed with exit 0 on 2026-12-14.
All 694 project modules were freshly compiled with Rocq 9.2.0 and OCaml 5.4.1.
The eight targets in [the kernel result](kernel-result.json) cover 6,675
direct project import edges. Recursive `coqchk -silent -o -R . ConLeche`
reported no axioms, type-in-type dependencies, unsafe (co)fixpoints or
assumed positivity. The check took 172.53 seconds and the sampled peak
process group RSS was 1,508,347,904 bytes.

[Launch](launch-tool-return.json) and [terminal result](terminal-tool-return.json)
record the actual driver call. [The archive](build.tar.gz) contains the complete
build directory including the input plan, sources, objects, markers, raw logs,
resource samples and receipts. It was compared to that directory with
`tar -dzf`. From the repository root, verify the saved bytes with

```sh
sha256sum -c verification/cloud/evidence/fresh694-linux-v1/build.tar.gz.sha256
```

## Theorem scope

[pi_nstr_persistent_success](../../../../rocq/AguaLArenaPersistentStringPromotion.v)
derives the optional copy, actual persistent interning, restoration of the
saved scratch flag, typed view and store facts, pool, slices and query
preservation. The copy loop reads from the current heap. Growth and live
slice preservation are used where global prefix agreement would be too strong.

The theorem assumes a live persistent parent, the original eleven-clause
promotion invariant, physical input stores and slices, pool and query validity,
the specified function bindings and handle bases, and successful finite
execution. This invariant deliberately omits freshness. The proof does not
require well-formedness of the temporarily cleared scratch image.

This result leaves assembly of the bindings, recursive promotion and scratch
reset to subsequent checks. It does not establish sufficient fuel, abort
restoration, full arena or native execution correspondence. Historical
accepted counts remain unchanged and `full_port_complete=false`.

Independent review of the scoped theorem and completed build passed. Readback
covered all 700 successful commands, their 3,500 evidence files, the 9,733
toolchain and library hashes, and the 1,388 recursive-check input hashes.
Each of the eight target compile logs reported a closed global context.
[The summary](kernel-summary.txt) omits blank lines. The original kernel
log remains in the archive under
`evidence/20261214T154619-5e7e78e626c445aa8570ca1107e0a14a/command.log`.
