# Frozen E7 source history through V15

This additive packet follows the E7 source-history packet committed by the root
agent in `542d1ca2`. It includes successful finite source captures V7 through
V15, their exact requests, root clearances, helpers and collected tool results,
and retained-source frontier calculations V6 through V15. It also includes the
frozen V16 request and helper, which are pending root clearance and unexecuted.
The earlier packet preserves the failed V2 capture; those bytes remain unused.

V15 retained-source calculation checked 4,911 inputs and found 2,948 known nodes
(536 project sources, 2,411 distribution sources and the external alias root)
and 14,215 ordered import edges. There are no parser blockers. The literal
source-header frontier is still open: eight missing source leaves, totaling
51,695 bytes. V16 is the exact request for that stopped frontier. Neither a V16
capture nor a V16 root clearance is part of this packet.

`native-explicit-e7-portable-stage-v3/files.json` indexes exact repository files
by byte size and SHA-256. Its sibling `identities.json` records the seven local
identity fields observed while freezing them. The file bytes are read twice;
the selected directory memberships are also checked twice. The NUL-delimited
`stage-paths.nul` names individual files, including packet metadata, rather than
directories whose membership could later grow. The root agent must review the
selection and verify the hashes before staging. This packet performs no Git
operation and grants no new acquisition or execution authority.

The source model preserves the nonmodule root's `.private` route and full
private/IR requirements on every transitive import. It does not authenticate
actual compiled `ModuleData`, companion files, provider selection or actual
runtime behavior. The independent required `.ir.sig` / `.ir` pair check remains
necessary because the loader can accept a missing signature. E3–E6 freezes are
unchanged. Semantic correspondence, actual compiled/provider closure, runtime
checks, kernel/proof acceptance and the final recursive audit remain open.
`full_port_complete=false`.

Absolute paths inside historical evidence are preserved provenance. The new
stage and file indexes use paths relative to the repository root; historical
records have not been rewritten for relocation. No original runtime source,
compiler, provider, artifact, process, lock or archive is read by this freeze.

The earlier V2 freeze attempt failed on comparison of an absolute historical
snapshot path with a relative file-index key, before creating selection files.
Its helper, draft note, logs and collected failure remain preserved. V3 changes
only that comparison, output names and the explicit failure-preservation scope.
