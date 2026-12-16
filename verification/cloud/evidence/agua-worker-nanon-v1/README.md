# Native push entry, scratch payloads and installation

These five targets are drafts. They are outside the [running kernel
request](../agua-rows-audit-v1/README.md). Their source graph contains
3,711 modules and 45,448 direct imports. Source entries match 3,601
from the joint request and 72 additional entries from the [anonymous
name audit](../x64-anonymous-v1/README.md). The remaining 38 include
twelve existing dependencies and 26 new files. Reuse requires exact
objects, dependencies and independently checked compiler receipts.

* `X64DriverNanonPush` follows the numeric decoder for 14 instructions
  after the lookup return. Its intended endpoint is the native call to
  `nanon_push` with arguments 0 and 7. The push body and result remain open.
* `AguaLPendingWorkerLimbSites` covers the five binary limb loops and
  two unary wrappers. Multiplication, division, power and both shifts
  retain payload obligations.
* `AguaLPendingHighVisit` connects scratch reset to reached pool calls.
  Nonempty literal offsets and the five remaining cursor updates
  are inputs to this draft.
* `AguaLPendingTailSites` addresses those five cursor updates. It
  leaves the nonempty literal case and the five corresponding payload
  effects open.
* `AguaLPendingAndConflicts` separates the ordinary guard from the
  inductive block comparison. The latter still requires agreement of
  canonical lists after conversion. Value and immediate checks remain open.

No compiler or kernel result is claimed. `full_port_complete=false`.

Expand the shared [delta](delta.json) before the diagnostic. The
[selection](selection.log) and [tests](plan-tests.log) concern plan
integrity only. No compiler or recursive result for the new work.
`full_port_complete=false`.

```sh
p=verification/cloud/evidence
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" \
  "$p/agua-worker-nanon-v1/inputs" "$p/agua-worker-nanon-v1/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```
