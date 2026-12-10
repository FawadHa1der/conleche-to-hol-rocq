# V7 finite-byte scope clarification

This additive clarification corrects one sentence in the immutable V7 contract:
“Archive payloads are not opened by this gate.” That sentence is too broad.

The executable `Inputs.all`/`Inputs.raw` contract reads and hashes **every**
explicitly pinned file in the finite root map, including any pinned whole archive
or split-part bytes present in that map. These are ordinary bounded byte reads
and full rereads, subject to the same path, identity, hash and total-size checks.
The gate does not decode tar/gzip or other archive formats, extract archives,
enumerate archive members, create archives, or infer a preservation claim from
payload contents. Whole-generation preservation still requires its complete
explicit job/collection/manifest metadata and independent review.

This corrects documentation only. The frozen candidate, executable source,
contract and prior evidence are unchanged. No actual finite map, archive bytes,
original runtime/artifact or process was inspected to write this clarification.
The exact future root map is an operational input, and this source-only author
does not claim that it either contains or excludes archive bytes. No execution,
compiler, proof or full-port authorization follows from this clarification.

Bindings:

- Candidate: `verification/cloud/persistent-string-promotion-recovery-source-candidate-v7.json`, SHA256 `eab08eac7731d8c585b1c04aa5a7e1d6b34e350f1ab4fbf9603bf6ae7a83e688`.
- Helper: `verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v7/recovery_operational_v7.py`, SHA256 `bafae6c6456f6100b9d35bac880a16b54c6de62c1bb0e2f19c5c068d2e65f5ea`.
- Immutable core manifest: `8080dad27499b628cca94119abaf6d6d8118b234cb4f9e86bd14a0a5e2791975`.

`execution_authorization=false`, `proof_acceptance=false`, `full_port_complete=false`.
