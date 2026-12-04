This separate v4 issuer is source preparation only. It issues no actual
certificate, acceptance, consumer authorization, build or proof execution.
Issuer v3 at 355f70ba, rejected consumer v2 at 03b350e7, and every earlier
source, test and independent counterexample remain unchanged.

All requirements of the frozen v3 contract at SHA256
`1473c7e36ee191c9666db9d2546ff493bbb12ee54c60af81be5492c76baa4911`
remain, except these explicitly separate version bindings and the additional
supported-topology guard below:

- Concrete consumer: `verification/cloud/rocq_extend_main_certified_v3.py`.
- Certificate: `rocq_main_origin_certificate_v4`.
- Issuance request: `rocq_main_origin_certificate_request_v4`.
- Returned verified record: `verified_main_origin_certificate_v4`.

The actual issuer Ref naturally binds this separate source through unchanged
SELF_SHA logic. Terminal, observation, bounded-acceptance, launch and payload
schemas stay unchanged. Existing full/partial/Main helpers stay frozen. V3 or
older certificates are not adapted, and their consumer authorizations cannot
name this v4/v3 pair. The concrete new consumer remains absent until this
issuer clears independent source review; the later consumer must pin the
reviewed exact hash before its own independent review. No circular hash,
placeholder approval or generalized chaining is introduced.

The new `supported_prefix_topology` guard performs metadata operations only
on the two exact scan roots used by frozen `fresh.libraries`: bin and lib.
The selected prefix, its ancestors and those two scan roots may retain their
existing directory aliases. The guard does not replace the old alias/path
identity or byte-inventory checks. Below either scan root, ordinary physical
directories are traversed, regular files are accepted, and file symlinks must
resolve to regular files. Their bytes and complete lexical bindings remain
subject to every existing inventory and path check; the guard grants no
permission to add a new file alias to an old certified inventory.

A nested directory symlink is rejected without traversing its descendants.
This is exactly the unsupported case omitted by the old rglob file inventory;
the new guard does not silently follow it or redefine historical inventories.
Dangling/cyclic aliases, symlinks to nonregular nodes, direct nonregular nodes,
missing scan roots and roots not resolving to directories also fail. In
particular FIFOs are rejected by metadata before any byte read can block on
them. Root aliases are distinct from nested aliases; a directory link below
bin/lib, including a runtime subtree, is unsupported because old rglob would
omit its contents. The guard does not invent an allowlist for those contents.

The guard runs after the explicit prefix binding before origin traversal,
before this issuer absorbs a Main report's inventory, before the second full
Main pass and after it, before certificate validation absorbs the retained
artifact inventory, and before and after its final full library enumeration.
Thus preexisting unsupported topology is rejected before the corresponding
inventory byte reads, and a persistent late insertion is rejected at final
verification. Original identity, sources, objects, compiler/copy chains,
complete raw receipts, resource policies, kernel summaries, saved independent
Main audit equality, exclusive snapshot/certificate ownership and validated
returned-anchor checks remain unchanged. No new assumption substitutes for
an omitted guard.

These remain finite repeated checks under the coordinator's immutable-input
discipline, not atomic filesystem snapshots or a claim to prevent concurrent
adversarial swaps between individual metadata operations. The guard follows
no observed nested directory alias and reads no file content itself. It does
not run a process, probe actual Main state or acquire a lock.

The source tests retain the 32 prior issuer cases with version imports/tags
updated and add metadata-only topology tests plus temporary fake certificate
regressions. They cover supported root/ancestor/file aliases, rejection of
nested directory aliases without descendant traversal, dangling/special
nodes, initial post-certificate and late alias insertions, and immediate prior
request-schema refusal. Byte reads are blocked during direct metadata tests;
real process/proof/lock calls and actual `.proof-native` reads stay forbidden.
The corrected consumer must separately retain the final kernel raw receipt
records together with all earlier receipts and closure inventories in one
final Audit. This issuer does not itself repair the rejected producer.

`proof_acceptance` and `full_port_complete` remain false. No actual issuance,
consumer authorization or future baseline exists from this source task.
