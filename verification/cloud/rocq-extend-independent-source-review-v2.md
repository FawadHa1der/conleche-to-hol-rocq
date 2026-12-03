# Independent Rocq extension source review, revision 2

The separately named extension candidate is cleared for a coordinator-scheduled
trial against an independently verified complete fresh origin. This is source
and synthetic-test clearance, not an executed extension, proof acceptance,
source correspondence acceptance, or a completed port. `proof_acceptance=false`
and `full_port_complete=false` remain required.

Reviewed files and SHA256:

- `rocq_extend.py`: `d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa`
- `test_rocq_extend.py`: `4493513cc80cd9bce2a13eb1b9f9085e86cdc8c3415b2fbd05ab271b279b1a6c`
- `ROCQ_EXTENSION_DESIGN.md`: `787ada4d1a2d415d6ad240ae3c96603bf0fa425c2526a081773350f5f560db13`

The frozen fresh driver (`b640fdbc...`), dependency helper (`e2edb01b...`), and
process runner (`d6b55ade...`) were unchanged before and after the review tests.
Their complete hashes are recorded in the JSON evidence below. No reviewed
candidate or accepted proof source was edited by this reviewer.

The first candidate (`8b5aa86b...`) was not approved. Its pinned fresh
kernel-result file did not bind the origin `identity.json`, so a modified
complete library inventory and a matching modified identity could agree with
one another without preserving the reviewed original baseline. Revision 2
requires a separately reviewed identity SHA256, rejects missing/nonstring/
non-lowercase-64-character anchors before metadata reads, and propagates that
identity hash through verification, copied origin evidence, command controls,
copy records, generation identity, request, and terminal result. An operator
must use an independently reviewed origin identity hash; computing a replacement
expected hash from unreviewed changed bytes would defeat the guard.

Source inspection found the following requirements implemented:

- The origin must use the exact frozen fresh-driver/helper/runner identities,
  selected Linux runtime paths and complete matching `bin`/`lib` inventory.
  An explicit kernel-result path/hash and independent identity hash are both
  mandatory. Extension generations, old incompatible formats and incomplete
  builds cannot serve as origins in this version.
- The origin plan must be exactly the transitive closure of the audited targets.
  Accepted/pending/explicit source provenance, staged source bytes, authoritative
  dependency sort and adjacency, version commands, every compilation receipt,
  direct prerequisite object, output object and raw evidence hash are checked.
  The recursive kernel receipt must bind every source/object in that closure
  and the exact target command; all four unsafe-assumption categories must be
  present once and empty.
- New source pins must cover the complete new plan exactly. Actual source paths
  and hashes are checked, including explicit external source roots. New
  authoritative `coqdep` sort and adjacency commands precede every object copy.
  Reuse requires unchanged source hash, unchanged import set and reuse of every
  transitive prerequisite. Changed descendants compile under the existing
  guarded runner and preserved special resource caps.
- Sources, metadata snapshots and reused objects are exclusive, checked,
  durable copies. A copy record explicitly distinguishes byte reuse from
  compilation and binds its original compilation marker/receipt, original
  kernel result and identity hashes, object/source bytes and new prerequisite
  marker hashes. Original evidence remains intact and is required to remain
  unchanged. No destination resume or overwrite path exists.
- Each new command binds control files and frozen code before and after the
  run. Immediately before and after the mandatory recursive kernel audit, the
  driver reverifies complete origin/source/toolchain identity, snapshots, new
  dependency receipts, and every destination module's copy/compilation chain.
  The final kernel receipt and empty-assumption summary are checked again.
  A generation containing only reused objects still runs its own whole-target
  recursive audit. Terminal success remains execution evidence with false
  acceptance/completion flags.

Independent execution of the 29 candidate synthetic tests plus 15 additional
reviewer tests passed: 44 tests, zero failures, zero errors. The additional
cases include malformed anchors before file reads, semantically invalid but
internally rehashed origin dependency/kernel receipts, every unsafe-assumption
category, unsupported origin identities, no extension origin or resume, an
all-reused generation that still performs fresh dependency checks and a full
recursive audit, identity linkage through all new receipts/copies, and
post-audit mutations of original identity, new source, dependency records and
self-consistently rehashed copy lineage.

All fixtures used temporary fake source/object/tool bytes. Real
`linux_job.run`, `fcntl.flock` and `subprocess.Popen` were guarded by mocks that
raise if invoked; only nested fake runners supplied synthetic command results.
No proof tool, shared proof lock, actual origin verification or real extension
was executed by this reviewer. The separate author's read-only actual-origin
smoke check is not counted as independent execution evidence here.

Review evidence:

- `evidence/rocq-extend-independent-v2/audit-source-v2.py`
- `evidence/rocq-extend-independent-v2/synthetic-tests-v2.log`
- `evidence/rocq-extend-independent-v2/review-v2.json`

This clearance is tied to the hashes above. A future partial-generation
certificate or extension-of-extension format is outside this review and needs
a separately named, versioned source review before any launch. Actual execution
still requires the coordinator's serial proof slot and a subsequent independent
result/source/correspondence audit.
