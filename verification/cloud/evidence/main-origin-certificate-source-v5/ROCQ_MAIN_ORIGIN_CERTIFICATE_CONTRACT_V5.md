This separate issuer v5 is source preparation only. Issuer v4 at fdd68a50,
its 42 passing author cases, both independent rejection reports, and all
earlier sources/fixtures/evidence remain unchanged. No actual certificate,
authorization, origin read, future baseline, proof job or lock is supplied.

All unchanged requirements of the frozen v4 contract at SHA256
`4a5305211a1256fdfea63f81bb49f99351ea9dfef4e7d89f33984fc071b1922b`
continue. The never-created concrete consumer path remains
`verification/cloud/rocq_extend_main_certified_v3.py`. The separate certificate,
issuance-request and verified-record schemas now end in v5. Its issuer Ref
binds this separate source by SELF_SHA. No old format is adapted, and any
eventual consumer authorization must explicitly bind the reviewed v5 source,
the later concrete consumer v3 source and the v5 origin schema. Terminal,
observation, bounded-acceptance, launch and payload schemas stay unchanged.

V5 preserves every pre-byte-read topology guard from v4. The metadata-only
scan still permits existing prefix/ancestor/bin-lib-root aliases and regular
file symlinks subject to the unchanged byte/path checks. It rejects observed
nested directory aliases without descending them, dangling/cyclic links,
nonregular nodes/targets and missing or nondirectory scan roots.

The scan now collects the exact lexical bin/lib relative paths of regular
files and supported regular-file symlinks. With its optional
`expected_library_sha256` argument, that set must equal the keys of the exact
already anchored inventory dictionary. This comparison detects new or missing
ordinary files as well as rejecting unsupported node types. It reads no file
bytes and does not infer byte identity from membership; every original full
byte hash, alias identity, resource, receipt and kernel check remains intact.
The entry scans may remain type-only before inventory traversal. The three
terminal scans always receive the payload's previously verified inventory,
never a freshly enumerated replacement baseline.

Each public path ends its provenance work with a terminal scan of supported
types AND exact anchored file membership:

- `verify_request`: after both full Main audits, report absorption, final
  byte/path/code checks and payload/resource-contract construction, immediately
  before returning that payload.
- `verify_certificate`: after inventory enumeration, final code, exclusive
  ownership and path-binding checks, immediately before returning the verified
  record and its original explicit certificate anchor.
- `issue`: after the complete verifier returns, validated-anchor equality,
  final code, certificate byte-hash and exclusive identity checks, immediately
  before returning only the already validated certificate reference.

This corrects the six preserved v4 counterexamples: an unlisted nested
directory alias or an ordinary file inserted at the final gather code guard,
final validator binding check, or issuer's own post-validator code guard.
Every such insertion must now refuse rather than publish a success reference.
The incomplete destination and all diagnostic evidence remain on failure;
no cleanup, resume or historical mutation is introduced.

These remain finite observations under the coordinator's immutable-input
discipline. No claim is made that a writer can be prevented from mutating
files after the final observation, or that a metadata scan provides an atomic
filesystem snapshot. Membership does not certify unchanged file bytes, and
supported alias shape does not authorize changes to an existing path binding.
Original explicit source/object/toolchain anchors remain mandatory.

The regression plan retains 32 issuer cases and ten topology cases with new
version bindings. Seven additional tests reproduce the six exact terminal
alias/file insertion hooks as required refusals and check that the exact
membership scan itself performs only metadata operations. All fixtures are
temporary and synthetic; real proof/process/lock paths and actual native/Main
evidence reads are blocked. The corrected consumer remains absent until
independent and root issuer clearance. Its later implementation must pin this
reviewed hash, retain the kernel raw records in the same final complete Audit
as the earlier commands and inventories, and apply terminal supported-prefix
membership verification before publishing its execution result.

`proof_acceptance` and `full_port_complete` remain false throughout.
