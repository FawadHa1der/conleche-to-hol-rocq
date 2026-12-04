# Completed-extension evidence review

Use `review_rocq_extension_v3.py`, SHA256
`35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281`,
only for read-only evidence review of the two exact supported frozen producers.
It is not a proof execution driver, correspondence acceptance decision, resume
authorization, or certificate permitting extension objects to be reused.
`full_port_complete` remains false.

V3 passed 58 candidate synthetic tests, their independent root rerun, and 11
separate adversarial tests. Root clearance is
`evidence/rocq-extension-readonly-root-review-v3/review.json`; independent
clearance is `evidence/rocq-extension-independent-adversarial-v3/independent-source-review-v3.json`.
Its actual read-only checks passed for byte v4 and writer879 v4; explicit anchors,
full reports and a compact summary are in
`evidence/rocq-extension-readonly-actual-v3/`. These corroborate the separately
recorded mathematical reviews and do not infer missing outer process exits.

The original `review_rocq_extension.py` and `review_rocq_extension_v2.py` are
preserved rejected candidates. Do not use them for acceptance. V1 accepted an
unsupported CLI spelling and lost some lexical path aliases. V2 fixed those
cases but missed external original-generation provenance aliases. The initial
V2 peer clearance was explicitly withdrawn in
`evidence/rocq-extension-independent-adversarial-v2/independent-source-review-v2-withdrawal.json`.
Every candidate, test result, reproduction and review remains preserved.

V3 requires caller-supplied result, identity and request SHA256 anchors. The
full-origin producer additionally requires an anchored reviewed launch plan
because its identity does not bind the outer resource request. V3 checks exact
sources, artifacts, receipts, copies, snapshots, authoritative dependencies,
resource policies and the whole recursive kernel result, then rechecks observed
bytes, inventories and path bindings. Original configurable resource
authorization missing from the inherited fresh identity is not invented.
Finite observations do not guarantee that files cannot change after return;
future consumers must perform their own required checks.
