This is the source-only contract for the separate
`rocq_main_origin_certificate_v3.py` issuer/validator. It creates no actual
certificate, acceptance, authorization, future baseline or proof execution.
The corrected consumer is not implemented by this step. It remains a separate
source task after this issuer's source review has cleared.

The frozen v2 issuer ad1f49ef and its contract
`ROCQ_MAIN_ORIGIN_CERTIFICATE_CONTRACT_V2.md` at SHA256
`4329f3554e714801d8c0145300bfe0cdf72709519002dd8750d132cc2cabaa42`
remain unchanged. All v2 guard requirements and record semantics apply to v3
except the four exact path/schema substitutions below. Version 3 is a separate
minimal source specialization; it does not monkeypatch, relax or silently
retarget the frozen v2 issuer.

| Item | Version 3 value |
| --- | --- |
| Concrete consumer source | `verification/cloud/rocq_extend_main_certified_v2.py` |
| Certificate schema | `rocq_main_origin_certificate_v3` |
| Issuance-request schema | `rocq_main_origin_certificate_request_v3` |
| Returned verified-certificate schema | `verified_main_origin_certificate_v3` |

Besides the version number in the module docstring, these are the only source
changes from ad1f49ef. The certificate issuer reference/hash naturally names
this separate v3 source through the unchanged `__file__`/SELF_SHA mechanism.
All guard functions are AST-identical except the single returned verified
schema string in `verify_certificate`; normalizing that exact string restores
AST equality. No ownership, returned-anchor, source identity, evidence,
inventory, path, kernel, resource or acceptance check is removed or changed.

V3 accepts only a v3 issuance request and emits/verifies only a v3 reference
certificate. A v2 request or certificate is rejected, even if its bytes or
review records are rehashed. A coherent review of the rejected v1 consumer
cannot name it as the v3 consumer. The concrete v2 file must exist at the
exact new canonical path and have an independently anchored source review
specific to this v3 issuer. Missing files/reviews or a different filename fail
before output creation. No old certificate is adapted, relocated, upgraded
or used as a new origin.

The unchanged `rocq_main_origin_consumer_authorization_v1` schema must now
explicitly bind the actual v3 issuer Ref, the exact separately reviewed v2
consumer Ref, and `origin_schema=rocq_main_origin_certificate_v3`. Its future
whole-kernel requirement remains true; chaining/resume/relocation and both
acceptance/completion flags remain false. The issuer is frozen and reviewed
first, the later consumer pins that known hash, and only a subsequent separate
review can authorize the concrete pair. This avoids circular hashes and dummy
authorization records.

Terminal, child-group observation, bounded-acceptance, launch-authorization
and payload schemas are unchanged. They still refer to the exact completed
Main producer 1b44 and frozen auditor 573652, using all original explicit
result/identity/request/audit/acceptance/terminal/launch anchors. The validator
still reproduces the full saved Main audit, keeps both compiler/copy lineage
kinds and every original generation, checks actual resource records and full
toolchain inventories twice, and preserves external Main source paths and
alias identities. No actual terminal or acceptance record is fabricated.

The full v2 terminal-certificate and snapshot ownership fix remains: regular
single-link files are required at entry/final checks, complete lstat identities
stay fixed, and issuance returns only the complete verifier's already validated
anchor. The final SHA/identity equality guard remains unchanged. A persistent
post-validation mutation, late hardlink or same-byte inode replacement fails.
These are finite repeated observations, not an atomic filesystem snapshot or
signed proof of coordinator attestations.

The rejected consumer v1 at SHA256
`7171a8be0c6d8cf91900eda9e0f98af9e915b10d548d5fe25daae126366d989e`
and its complete source/test/diagnostic/rejection evidence remain unchanged.
Its late-new-evidence gap is not repaired by this issuer. The separate consumer
v2 must retain the complete post-kernel closure audit through result
publication, including all receipt/raw files and fixed source/object/marker/
copy/attempt/snapshot inventories. That consumer and its tests require their
own independent source review before any actual authorization.

The v3 fake-only test source preserves all 29 v2 regression cases and adds
three version-boundary cases: v2 requests fail, returned v3 tags are exact and
v2 certificate tags fail, and the old consumer filename fails despite coherent
temporary fake review references. Every fixture remains under a temporary
directory; real processes, proof tools and locks are blocked, and actual
`/workspace/.proof-native` reads are forbidden. Temporary fake source and
review records are not production authorization. Both `proof_acceptance` and
`full_port_complete` remain false throughout this source step.
