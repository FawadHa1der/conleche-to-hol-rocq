# V7 recovery gate field-count clarification

The recovery scheduling gate has **exactly26 fields**, as consistently defined
by `recovery_operational_v7.py:GATE_KEYS`, `schemas.json:GATE_KEYS` and
`inert-root-gate.json`. The immutable CONTRACT sentence calling it “exact27”
is a documentation count error and is superseded by this clarification. No
intended field is added or removed, and no executable or schema change is made.
The separate actual-peer record has27 fields; the root disposition has29.

The exact26 recovery gate keys are:

```text
all_command_receipts_listed
all_intervening_jobs_listed
auditor_bundle
base_plan
command_argv
concrete_recipe
destinations
expected_request_sha256
fresh_root_absence
full_port_complete
guard
independent_boundary_review
input_refs
issued_utc
issuer
launcher
one_shot
plan
post_disposition_history
proof_acceptance
recipe_sha256
resource_contract
schema
serial_slot_assigned
source_peer_review
source_root_review
```

This additive record binds to these unchanged frozen sources:

- Candidate `verification/cloud/persistent-string-promotion-recovery-source-candidate-v7.json`: SHA256 `eab08eac7731d8c585b1c04aa5a7e1d6b34e350f1ab4fbf9603bf6ae7a83e688`.
- Contract `verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v7/CONTRACT.md`: SHA256 `95114b16c151d350885a509ec9cb7282a49b396cb90d3b34bcc503add70524a2`.
- Helper `verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v7/recovery_operational_v7.py`: SHA256 `bafae6c6456f6100b9d35bac880a16b54c6de62c1bb0e2f19c5c068d2e65f5ea`.
- Schemas `verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v7/schemas.json`: SHA256 `f36094e4d371825fc041a2355c53e42b110c5ffc0f890a2653968bc8a9f374ef`.
- Inert gate `verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v7/inert-root-gate.json`: SHA256 `e9452f46a2fcada65ab4283fd93ea1841893c2508f16081729f80ddcd00fe2f0`.

All frozen source bytes, the original documentation and the independent
reviewer's failed documented-count check are preserved. This correction was
prepared from retained source files only; no actual evidence, gate, runtime,
compiler, auditor, process or archive was accessed or activated.

`execution_authorization=false`, `proof_acceptance=false`, `full_port_complete=false`.
