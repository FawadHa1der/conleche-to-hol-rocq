# Test the type of the row 1393 induction clause

The [isolated experiment](focus_committed.py) uses the original GoodB
definition, the success proof, the original inductive clause and the
zero and successor goals. Ten types and seven predecessor operations
are uninterpreted in this diagnostic. It cannot certify any source,
inductive definition or registry entry in the integrated replay.

Check whether an unconstrained error type prevents the original
relation from being defined. Require an unchanged kernel snapshot
if it fails. Then try a construction using the GoodB success equality,
the rules, induction and cases, the original polymorphic versions of
all three theorems and a universal equivalence. The [model](focus_model.py)
checks the complete typed statements, including their type variables.
Passing this experiment still requires review against the real upstream
definitions and full replay.

From the repository root run the offline tests using
`python3 -B -m unittest discover -s verification/cloud/evidence/hol-rows-1393-focus-v1`.
The [first attempt](tests.log) ran inside the evidence directory
and failed to locate repository paths. [All seven tests](root-tests.log)
passed from the root. The [order fix](preflight-order.patch) handles
HOL's generalization order and keeps the left-hand application order
in the primitive definition. The [eight tests](order-tests.log) and
[unchanged trial digest](preview.json) were checked before launch.

`registry_credit=0`, `proof_acceptance=false`, `full_port_complete=false`.

## Observed result

The [monitored trial](verify-driver.log) reproduced the unreflected
type variable error on the original declaration with no change to the
kernel snapshot. The normalized construction then produced both
theorem triples, their equivalence and both elimination theorems.
The [archive comparison](verify-archive.log) matched all 24 members.

The [independent checker](review_signature.py) verified both receipts,
the abstract signature, the GoodB primitive and the seven witnesses.
Its [report](independent-signature.json) reproduced byte for byte and
[four negative tests](independent-tests.log) passed. This experiment
supports trying the construction in the real registry. No component
coverage is added.
