# Held coherent recovery route

`build.draft02.py` is the selected pure, finite source transformation. Its `build(metadata)`
API takes exactly nine authenticated byte buffers and returns four held output
buffers plus derivation metadata. It has no filesystem, process, provider or
runtime-source execution interface. The held files are proposals for root's
later placement; their target paths have not been reserved or observed absent.

The helper output is byte-for-byte the reviewed one-key repair `ce4f8d19…`,
208248 bytes. The plan retains its V13 schemas, all 18 null actual anchors,
false authority flags, proof recipe, history, policy and resource fields. All
892 original `source_inputs` path/hash pairs remain exact; six explicit pins
are added: the proposed operational helper, held repair candidate, repair
manifest, repair freeze, final independent candidate review and the held-only
root review `90fabf58…`. The latter clears the held candidate only.

The four helper slots of `historical_representation.source_clearance_context`
refer to the new held evidence. The three provider slots and all remaining
representation fields stay exact. The inspected runtime readers do not parse
this descriptive context or recursively select its referenced checked maps;
they authenticate the explicit `source_inputs` leaves. The new source map
therefore declares all six additions directly. Offline review provenance does
not silently enlarge the operational selection.

The outer changes only the RHSs of `V7_PLAN` and `V7_PLAN_SHA`. The guard changes
only the RHSs of `V7_PLAN`, `V7_PLAN_SHA`, `V7_OUTER`, `V7_OUTER_SHA`, `V7_REVIEW`
and `V7_MODULES` (only its recovery entry changes). All bytes outside those
ranges, every existing function/class source and all other module AST nodes
are conserved. The helper's one-key delta remains exactly the separately
reviewed repair. The emitted plan and guard agree on the helper descriptor;
the outer and guard pin the exact emitted plan, and the guard pins the exact
emitted outer. No generated source is executed by this packet.

The plan map excludes its own target, dependent outer/guard targets and future
combined peer/root records. Future actual placement, canonical helper review,
combined root/peer hashes and MAT source/reviews remain null. This is the first
acyclic source stage, not a combined-route or runtime clearance. Root must
authenticate concrete placements and issue the required subsequent source
reviews before any operational use.

Author fixtures passed 398 checks and 95 rejection cases (actual chunk
`545497`, exit 0). Two deterministic builds ran with filesystem and process
interfaces blocked. Checks cover complete byte/AST conservation, exact output
joins, all old pins, authority flags, same-count injected dependency cycles,
closed metadata sets, malformed/duplicate/nonfinite JSON and immutable byte
inputs. The fixtures read only ten bounded source/metadata leaves, including
the builder itself (1008523 bytes). Independent source review is separate in
`independent-v1`.

Before freezing, draft01 was found to expose its fixed held-root descriptor by
reference in the returned report. Draft02 changes only that expression to
return a defensive dictionary copy. The superseded source and all earlier
test evidence remain intact. A focused guarded regression reproduces the old
mutation effect in an isolated namespace and verifies that multiple returned
report/file-map mutations cannot affect draft02's constants or subsequent
derivations. Its 34 checks passed (actual `223fbb`, exit 0). All four held byte
buffers and the entire derivation report remain identical to the original
398-check/95-rejection result. The emitted operational sources never contained
this author-builder metadata alias.

Canonical files, both failed capture generations and old source evidence are
unchanged. No proof, provider, archive, absence scan, request issuer or capture
ran. `full_port_complete=false`.
