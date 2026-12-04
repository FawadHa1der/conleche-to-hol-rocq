# Independent source review of recursive name promotion design v1

The proposed bounded successful-run design is supported by the inspected source.
No blocking design defect was found. This finding permits planning new source
increments; it is not proof acceptance, a compiler result, or execution
authorization. The recursive endpoint remains unimplemented. The persistent
string bracket remains source-reviewed only for this review; no live proof
output was read. `full_port_complete=false`.

The review binds the design Markdown (`9eb101e16da213f084db6a976143feb31a406ac39db6111314fe4221af371eed`),
paired JSON (`594f22f787115b01eaf5e5a828fea79ba14f0fd9829091c8bb5c694782b3eac2`),
source manifest (`4ee82ceb441fcccdedde644cfee760dcb6201be9fa472970c3fca31b9cd69490`),
and anchors (`4190ec0b0b218fede9d1717ef44f5f47875aff06c6e71760d69728093ce9bdc1`).
Independent byte checks cover all 84 recorded Rocq declaration statements,
11 upstream files against the pinned con-agua Git tree, the eight generated
declarations and their source-name bindings, the 694-source frozen closure,
and the original frozen control inventory. Anchored reconstructed generated
`.v` reads were explicitly permitted; no build object, prefix, native result,
proof lock, generator, dependency tool, compiler, or kernel was used.
No applicable `AGENTS.md` was found in the workspace/repository ancestors or
repository file inventory. The continuation guide and handoff were read.

## Source correspondence and memo update

Pinned `ConRon/Arena/Promote.lean:88` checks zero fuel before persistence, then
checks the name memo, reads the node on a miss, recursively promotes only a
string/number prefix, interns persistently, and inserts the original handle.
`ConAgua/Arena/Promote.lean:188,222` and exact `Fn1307/Fn1347` implement this
order. The arm reads parent and payload before recursion. For a string, both
saved offset and saved length must survive recursive calls and the referenced
slice must survive persistent pool copying. A numeric payload must retain its
exact natural value under the explicit number-fit invariant.

The second `pn_find(h,0)` is essential. Its output is read in the successor
memory after `pn_arm`; the original probe slot cannot be reused. On a hit,
`memoPutBody` skips only fresh-key insertion/growth and still writes the supplied
new result into `j*4+3`. `promote_n` returns that supplied result, rather than the
putter's zero return. Therefore the typed insertion equation is valid for an
overwriting map insertion as well as a fresh insertion. It must not mean an
insert-if-absent operation.

There is a useful existing source interface beyond the design's 84 anchors:
`AguaLFrontSparsePutHit.front_sparse_put_hit` proves an actual hit invocation
produces `FrontSparseRelation final (bindFront sparse key value)`, together
with exact `memoSetValue` memory and caller-local restoration. Its proof uses
`memo_model_hit_slot` to derive region membership, live epoch and both exact
keys, and `front_sparse_overwrite` to retain unique keys and probe reachability.
It does not require equality with the previous stored value. Together with
`front_memo_put_fresh_invoke`, it gives both actual put branches the same
logical update shape once a typed-handle/word-map bridge is proved. No
descendant-exclusion lemma or presumed second miss is required for this route.

The new bridge must keep the stronger key restrictions of a name memo:
`(encode h,W0)` with bounded handle keys. The frontend codec accepts a wider
key domain; it cannot simply be renamed. Its value relation proves bounded
word equality, while persistence/liveness/canonical equality come from the
separate semantic invariant and the constructed result. On an overwrite,
soundness for the updated key follows from the newly constructed equality;
all other bindings follow from old denotation preservation. A previous result
need not be handle-equal to the new result. Array146/control140 must receive
its own frames, including preservation across the three constructors; it is
not a member of `walkMemos`.

## Fuel, WF and semantic strength

Simultaneous induction on the interpreter fuel is the appropriate physical
proof shape. The pinned `PromoteNRef.pn_rel` does exactly this for `promote_n`
and `pn_arm`. The source fuel is a separate word: the former passes `f-1` to
the latter, and the latter passes that same argument to its child. Successful
outer execution rules out `f=W0` before using the nonwrapping predecessor
identity. The arm must not introduce another decrement or a general `f>0`
requirement: its anonymous branch can succeed at source fuel zero. An auxiliary
arm theorem should make its arm computation explicit and include scratch-tier
context if it is restricted to internal calls, as in the pinned name proof.

Rank plus liveness supplies canonical denotation and strictly smaller child
ranks. It does not supply actual memo, allocation, pool-copy or interner
success. The proposed outer-success premise is legitimate partial correctness
and does not hide a sufficient-fuel/termination theorem. The proposed later
`rank h < sourceFuel` bound is conservative for the pure name-prefix recursion;
word representability, concrete resources and interpreter-fuel construction
remain separate work.

The stronger memo-soundness and input-liveness assumptions are explicit and
necessary. Pinned `PromoteMemo.VP` has only decoded equality, width and persistent
tier; neither it nor `PMemoR` establishes a live row or canonical denotation.
The physical persistent-input branch also does not validate a row. An actually
represented empty map is the primary useful specialization; an arbitrary
zero-filled array is not automatically a `MemoRelation`, which includes epoch,
region and reachability constraints. Actual `promote_clear` composition remains
open, and the existing `memo_clear_invoke_empty` itself requires initial physical
representation.

The exact eleven-clause promotion WF retains scratch consistency and scratch-off
emptiness and omits only freshness. Clearing the scratch flag while retaining
scratch rows is not an instance of this WF and is certainly not full `NWFAt`.
The design correctly avoids applying `number_actual_typed` to that image.
`number_invoke_actual` has no typed-WF premise: its physical `NameStores`,
constructor bases, exact code lookups and successful invocation provide the
physical outcome and frame. Original eleven-WF `consP/consS` plus number-fit
can establish bounded association-list support even for shadowed entries,
by the same `find_entry_present` argument used in the full-WF wrappers.
The table-level find/push lemmas then apply without off-image WF. Capacity must
come from the actual successful persistent miss/post-store, not from an added
capacity endpoint premise. Reflagging and `n_persistent_checked_from_off`
restore the original arbitrary flag word and the original typed scratch mode.

The anonymous physical protocol returns index zero on an append. Exact typed
correspondence therefore needs the original `consP`/view argument showing a
persistent anonymous miss has no anonymous nodes, and the complete actual
post-`NameStores` result. `nullary_intern_model` supplies only its nullary store
component; `AnonPost` alone loses the exact successor graph. The design marks
this gap correctly. The actual persistent-push theorem
`anon_call_stores_persistent` is a useful input but must be composed through the
real nullary interner and saved-flag bracket.

At rebuilt string/number nodes, parent handles can change. Immediate-view
equality between the original and result would be incorrect; canonical NAME
denotation equality is the right endpoint. Old views imply pointwise
`nDenoteAux` transport at fixed fuel, and rank/canonical-fuel lemmas are needed
to compare `nDenote` when the store count grows. No new-node derived-word
equality or recursive-parent correctness callback is silently assumed.

## Nine-group frontier and next minimal source increment

| Group | Independent assessment |
|---|---|
| F1 | First implement old-view/canonical-denotation transport and both representation overlays for all three persistent constructors. Existing fixed-view/rank and string-validity table lemmas provide the ingredients. |
| F2 | Numeric bracket is a real missing result. Use original eleven-WF for table support, the WF-free physical invocation for the cleared call, actual miss capacity, and restored WF/pool/slice/locals. |
| F3 | Anonymous bracket must expose exact successor store and derive index-zero alignment; retain all numeric/string overlays and pool/slice context. |
| F4 | Add the name codec/representation bridge, soundness and actual frames. Reuse `front_sparse_put_hit` and fresh-put invocation for overwriting/fresh logical insertion respectively. |
| F5 | Readers must discharge actual width, scratch visibility, tag and row-count guards, and reconstruct saved string/numeric payloads under eleven-WF plus overlays. The full-WF string reader is not directly reusable. |
| F6 | Define the finite name-only checked computation with persistent-first and memo-before-view ordering, exact source fuel, and overwriting insertion. Prove soundness from empty or explicitly sound initial maps. |
| F7 | Preserve a transparent exact finite execution decomposition for both declarations, saved locals, second probe and both put branches. It may be developed independently, without asserting semantics of recursion. |
| F8 | Only here combine the pieces using simultaneous actual interpreter-fuel induction. Live/equal-denotation child results must be induction conclusions, never public callback premises. |
| F9 | Actual empty-memo initialization and later level/four-store lifts remain separate, including complete synchronized flags and non-name invariants. |

The next minimal implementation should be a new F1 companion module, leaving
every frozen source untouched: (1) transport `nDenoteAux` through old-view
extension, (2) use old-rank and canonical-fuel facts to preserve old `nDenote`,
and (3) preserve `NStoreNumbersFit` and `NStoreStringsValid` through successful
`nPersistentInternChecked` under explicit validity of the inserted payload.
These statements should quantify the concrete checked operation; they should
not accept a guessed final store or semantic frame. After separate source
review, freeze and actual checks for that increment, proceed to F2 and F3 as
separate new modules. F1/F2/F3 need not introduce the full recursive theorem.

## Retained scope limits

The design accurately identifies `PromoteL.lean` as the level model. Its param
arm calls name promotion and then `pi_param`; max/imax thread memory through
two sequential level calls. A name result cannot establish level, level-list,
expression or full `AState` preservation on its own. The conservative name
write footprint and exact final scratch flag are separate from raw scratch
record/slot-byte identity. Full AM/error identity, actual successful-run and
resource construction, scratch drop/reset, saved-top restoration, slot
generations, epoch behavior, native compiler/ABI/instruction encoding/ISA
refinement and final recursive audits remain open. No accepted counts or
completion flags are advanced by this review.
