# Independent HOL remaining100 outer V4 source review

Disposition: **changes required; source review not cleared for launch**.
Frozen launcher `f7c1233d`, plan `6bb77664` and source freeze `ff176701` were
verified without modifying them. This review reads only repository sources and
retained metadata/log copies and executes extracted pure predicates against
fictional fixtures. It does not import the launcher or run preflight, a proof
tool, native tool, process scan, prefix/tree scan, resource probe or proof lock.

## Blocking findings

**HOL-V4-01: disappearance does not fail the fresh group scan.** Launcher lines
281–284 record `FileNotFoundError` and `ProcessLookupError` in `disappeared`, but
the final condition checks only `members` and `errors`. Both independent fake
entries return a successful report with a nonempty `disappeared` array. This
contradicts the stated incomplete-observation refusal and is inconsistent with
the explicit empty-disappeared requirement on recorded absence. Require
disappeared to be empty, preserving the rejected observation evidence. This
does not turn finite process sampling into an atomic process snapshot.

**HOL-V4-02: the fresh raw-stat parser accepts malformed identity/state/domain
records.** Launcher lines 277–278 use the directory name as PID and parse only
the text after the last closing parenthesis. Independent fake entries with a
different raw PID, a nonnumeric raw PID header, `UNKNOWN` state, negative pgrp,
or negative start ticks all pass when the reported group is unrelated. Validate
the raw header against the enumerated PID, a complete state token, field shape
and numeric domains before admitting the row. Preserve valid comm fields that
contain spaces or closing parentheses. Five independent malformed cases
demonstrate this gap; malformed short/nonnumeric-tail and permission errors do
already fail. These are fictional parser counterexamples, not claims that the
kernel produced malformed live data.

Both defects were inherited unchanged from V3. AST identity establishes that
inheritance; it does not exempt V4's current scheduling claims from review.
Publish a new candidate and freeze rather than editing the reviewed V4 bytes.

## Existing evidence and failure boundaries

The 80 author cases reran: four positives and 76 rejected negatives. Added 67
independent cases cover typed equality, collection/outcome/receipt schema and
primitive types, duplicate/nonfinite/trailing JSON, synchronized false-success
and acceptance-waiver mutations, raw-stat/state consistency, and fresh fake
process observations. Of these, 46 negatives reject, two normal process cases
pass, four typed comparisons correctly return unequal, seven fresh malformed
or incomplete cases incorrectly pass, and eight deliberately hash-bypassed
record mutations expose missing semantic redundancy.

Those eight recorded-row mutations are **not actual digest bypasses**. The fake
Snapshot intentionally disables digest checks to isolate predicates. V4 pins
the complete historical records; a real changed record fails the guarded hash
layer. Independently, all 165 native and 168 promotion recorded observations
have consistent raw/structured PID, pgrp, start ticks and state, unique positive
PIDs, and valid numeric domains. Consider reusing a strict row validator in
recorded gates, but the mutated-record outcomes do not invalidate the current
pinned rows or demonstrate a scheduling exploit through immutable inputs.

The source freeze's 77 checked inputs, five earlier-candidate pins, all 41
selected archive metadata copies, and all additional fixture inputs were
rehashed: 95 unique input files remain unchanged. The promotion gate requests
all 46 configured failure controls and all JSON reads use their pinned hashes;
the repository fixture provides the selected metadata and omits only opening
the external outer log. That external log, current installed identities and
live filesystem frames remain actual-preflight obligations. No failed object
file, entire failure archive or repaired current Rocq source was read here.

The failed694 gate binds the exact request/result/last compiler receipt,
initial request/log, archive-preservation descriptor, collected outcome and all
37 receipt leaders. It refuses success, resource-stop reinterpretation, kernel
claims, wrong request/source/policy linkage, acceptance flags and reordered or
incomplete leader histories. The old source path is a historical label tied to
its preserved hash, not a requirement to restore the repaired working tree.
The native failure gate remains AST-identical to V3. Neither failure becomes a
proof origin, successful native audit, completed kernel audit or retry waiver.

The evaluated preflight expression sends all 37 promotion groups plus the
native group to the fresh scan. The fixed HOL producer plan, 242-unit accepted
mathematical origin, 100 selected sources, 516 exports, 106-command recipe,
interpreter/source bindings, guarded Snapshot final closure and resource policy
remain unchanged. No new mathematical acceptance is claimed by this review.

## Remaining root scheduling boundary

V4 covers only native2970 and failed694 session58410. Parent reports a newer
prefix1713 preparation failure after the freeze, with collected session21440
and group absence to be bound separately by root. This review did not inspect
those newer runtime records and does not treat them as covered by V4. Root's
serial-slot disposition remains necessary after source correction, independent
review and exact launch selection. No actual scheduling or launch clearance is
given here. Actual execution, proof acceptance and full-port completion remain
false.
