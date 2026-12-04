Use the separately versioned v2 auditor for any future reviewed source-staging
audit. The v1 auditor's source clearance is superseded by the preserved temporal
closure rejection. This defect was found before any actual staging/audit run;
it does not revise the independent accepted default-build audits.

Frozen v1 files remain unchanged. The synthetic rejection is retained under
`evidence/native-helper-stage-v1-late-mutation/`. Its full-audit fake fixtures
demonstrate 33 late persistent changes that v1 wrongly accepted, plus three
cases where the return expression reported newly read, unchecked source/stage/
auditor hashes. Runtime/provenance leaves were explicitly mocked; no real Git,
audit, compiler, proc scan or lock was invoked.

V2's invocation has a new required independent source anchor:

    python3 -I -B /ABS/review_native_helper_stage_v2.py \
      --plan /ABS/staging-plan.json --plan-sha256 REVIEWED_PLAN_SHA256 \
      --receipt /ABS/ATTEMPT/receipt.json --receipt-sha256 FINAL_RECEIPT_SHA256 \
      --auditor-sha256 REVIEWED_V2_AUDITOR_SHA256

This is a template, not a concrete launch command. The v2 source pin is separate
from the old staging plan's `NEW_FILES` list, which still names the immutable v1
auditor. V2 checks its explicit caller-supplied source hash before auditing,
retains that anchor in its terminal guard, and reports it unchanged. It does not
pretend the old worker command's input map included v2. No old contract, worker,
preflight, plan or auditor was edited to introduce this new source dependency.

Before the source/tool/default/origin replay callbacks, v2 retains all validated
stage inputs/outputs, canonical receipt and raw evidence, started record,
acquisition logs, and complete tree fingerprints for the staged workspace and
runner attempt. Each file fingerprint includes bytes, device, inode, mode,
link count, size, mtime and ctime. Tree membership includes empty directories,
with directory identity metadata. Unexpected links are rejected; selected tool
links must remain inside their selected prefix.

The same guard covers both selected complete tool distributions, both accepted
default source/build trees, and the defaults' raw attempt and phase output
trees. Default receipt input/output/command/evidence locations are derived from
the exact frozen core plan and its independent source review before selecting
those trees. The fixed core plan, source review, `hol_evidence.py` and frozen
worker source are retained explicitly: some are read by the default auditors
without appearing in the original worker command's input map. Canonical file
anchors are added individually, with conflicting duplicates rejected.

All source checks, tool scans, actual prerequisite replays, origin checks and
the old final receipt/input/output checks finish first. Then one final pass
uses only filesystem operations and compares every retained file, tree and
system-alias fingerprint. There are no further Git/provenance callbacks or
fresh digest reads in the result construction. Returned auditor, stage and
source digests are the original validated anchors.

This closes persistent mutations during the known validation hooks. A finite
filesystem pass is **not** an atomic operating-system snapshot against arbitrary
concurrent or later writers. The report states that limit. Future actual audits
still need root scheduling; the complete prefix/default-tree rereads can affect
page-cache memory and IO. No resource or execution approval is granted here.

Eight guarded synthetic tests cover 72 prerequisite/origin/final-receipt
mutation combinations, including source and Git edits, raw/log edits, new
build/cache/control entries, same-byte identity replacements, same-size/mtime
source edits, tool/default-origin mutations, the three formerly omitted fixed
controls, and returned source anchors. Additional cases exercise exact default
contract derivation, bounded paths, conflicting anchors, evidence self-reference,
tool-link containment and an unchanged full synthetic audit. All real process,
audit, lock, proc and tool-scan calls are blocked. Production dependency metadata
collection is tested using temporary synthetic pinned buffers; no actual proof
evidence or installed tool inventory is audited by these tests.

The original stage-only scope remains: both actual default audits are hard
prerequisites, no helper build dispatcher is implemented, the proposed resource
caps remain unapproved, and `full_port_complete` remains false.
