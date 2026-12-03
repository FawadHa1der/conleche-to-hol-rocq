# Independent partial-certification source review

The separately named partial-certification helper is cleared for the
coordinator's reviewed preparation and one new recursive kernel audit. This
clearance covers source and isolated synthetic tests only; it does not certify
the proposed 583-module origin or report an actual kernel result.

Reviewed candidates:

- `rocq_partial.py`: `5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271`
- `test_rocq_partial.py`: `a326e3f5d0647f1f220fcbb5ece15e302a77bca8520da0e350381b19bc44fa69`
- `ROCQ_PARTIAL_CERTIFICATION.md`: `38a5768c82d9dd577288fb7d4aa6a5c9dd47e8ba173b26da6baae73fbc42ccdb`

The extension verifier `d68c6f2a...`, fresh driver `b640fdbc...`, dependency helper
`e2edb01b...` and runner `d6b55ade...` were unchanged before and after these tests.
Full hashes are bound in the independent JSON report. No candidate or original
proof build was edited by this reviewer.

The complete helper, its design and tests were inspected. No blocking source
issue was found. The three operations preserve a clear boundary:

- Preparation starts from an explicit reviewed origin identity SHA256 and
  reconstructs the exact full original source/provenance/toolchain contract,
  version receipts and full-plan dependency sort and adjacency. It verifies
  every retained compiler marker against actual success receipts, source and
  object bytes, and direct prerequisite objects. The retained set must be
  nonempty, known and dependency-closed. Its computed maximal frontier covers
  exactly the subset, and its count must match the explicitly requested count
  before a destination is created.
- The destination contains exclusive durable source/object copies and evidence
  snapshots. Copy records bind original identity, compiler receipt/marker and
  prerequisite source/object/receipt identities; a manifest binds those records.
  Preflight hashes bind the full original information, subset plan, snapshots,
  copy manifest, driver/helper identities and frontier. Verification recomputes
  the entire origin and compares it exactly, rather than trusting stored
  successful counts or descriptors. Original staged source bytes remain
  authoritative even if a current working-tree source has been repaired.
- Execution requires an explicitly reviewed preflight hash and refuses any
  previous attempt evidence or terminal result. It runs one new guarded
  recursive `coqchk` over all frontier targets, with every subset source/object
  and generation control file bound as inputs. It reverifies origin, copies,
  toolchain, evidence and actual kernel receipt after execution, and requires
  all four unsafe-assumption categories to be empty. The separate certificate
  binds the preflight, subset plan, copy manifest and actual new kernel receipt.
  The read-only certificate gate reconstructs these checks and exact scope.

There is no invented old full-plan kernel result. The proposed failed target
cannot enter the subset without a retained successful compiler marker and all
its dependencies. `rocq_extend.py` revision 2 remains unchanged and refuses the
new `partial-result.json` format. Any later extension support for this format
needs its own source review. All acceptance/completion flags stay false.

The 24 candidate synthetic tests and 10 independent reviewer tests passed:
34 tests, zero failures and zero errors. Added tests cover malformed identity
anchors before file reads; internally rehashed full-plan dependency and retained
compiler receipts that omit a real prerequisite; rehashed copy-manifest/preflight
lineage changes; redirected evidence snapshots; rehashed kernel receipts that
omit an object or name the failed target; each unsafe-assumption category;
changes to the retained marker set after preparation; and exact command/input
and resource-limit propagation for the proposed 3600-second, 4-GiB-cap,
7-GiB-reserve audit.

Every test used temporary fake source/object/tool bytes. Real `linux_job.run`,
`subprocess.Popen` and `fcntl.flock` were forbidden by raising mocks, except for
narrow fake-runner substitutions that only generated synthetic receipts. This
reviewer did not prepare or verify an actual origin, acquire the shared proof
lock, or run a compiler/kernel. The coordinator must separately inspect the
actual generated preflight and subsequently audit the new kernel result.

Evidence is preserved in:

- `evidence/rocq-partial-independent-v1/audit-source-v1.py`
- `evidence/rocq-partial-independent-v1/synthetic-tests-v1.log`
- `evidence/rocq-partial-independent-v1/review-v1.json`

`proof_acceptance=false` and `full_port_complete=false` remain in force. This
partial certification route accepts neither the failed writer theorem nor any
source/native correspondence or complete port claim.
