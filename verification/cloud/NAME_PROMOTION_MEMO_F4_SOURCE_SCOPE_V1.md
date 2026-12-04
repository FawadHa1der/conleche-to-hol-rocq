# F4 name promotion memo source increment

This is source preparation only: five new modules, 698 lines and 58 proposed
proof scripts. No compiler, coqdep, kernel, HOL or native job ran. The new
855-module / 8,369-edge source map preserves every row, import, source hash,
target and full order prefix of the frozen 751-module F3 map, including its
739, 696 and 694 predecessors. It adds 99 existing memo prerequisites and
five new companions, with prerequisites interleaved as required by the
complete topological order. No old source, statement, control, launch or
queue is edited.

The authorization is F4 only in
`persistent-anon-f3-root-source-review-v1.json` (SHA256
`02bb10cf710767ef089c0d622aac0d7a3bc7f2b6000dd6c61fda27619d32eb70`),
with the earlier recursive design and its reviews retained unchanged. All
898 inputs bound by that root review are rehashed before and after source
preparation. Historical receipts are not revised to include these additions.

`AguaLArenaNamePromotionMemoCodec` defines the exact schema146/control140,
a typed name-handle-to-optional-name-handle map, an empty map, and overriding
binding. Its codec uses `(encode key,W0)` and accepts exactly bounded 32-bit
keys with zero second word; its logical value relation is `stored=encode
result`. Bounded keys exclude the 64-bit tombstone. The word-map projection
rejects out-of-range words and maps typed results to encoded words. Exact
roundtrips, encoded lookup and pointwise binding agreement with `bindFront`
are proved. There is no function-extensionality axiom or unbounded-word
truncation claim.

`AguaLArenaNamePromotionMemoPhysical` defines a transparent typed
`MemoRelation` with that codec/value relation. Both directions of its bridge
to the existing full-word `FrontSparseRelation` are proved, including bounded
key support, value equality, active slots, uniqueness, stamps, region bounds
and reachability. Pointwise map agreement suffices; the stronger typed
relation is not assumed merely by renaming the sparse relation. The bind and
empty specializations are derived. The zero-initialized-memory corollary has
explicit zero-array/control premises and is not used to equate epoch clear
with byte zeroing or to assume arbitrary old maps are empty.

`AguaLArenaNamePromotionMemoSound` is a separate INITIAL structural invariant:
every logical binding has a live key, a live persistent result and equal
canonical typed denotations. This semantic property is stronger than upstream
PMemoR's bounded persistent-value representation, and is never inferred just
from stored bits. Empty soundness is unconditional. The mathematical bind
lemma takes a sound entry in the current store; no recursive call result is
assumed in an actual-execution theorem. Old-live append and successful
checked-persistent transport use F1's canonical denotation transport with the
original rank, including the changed canonical fuel. The invariant is not
asserted on flag-cleared retained-scratch typed stores.

`AguaLArenaNamePromotionMemoFrames` derives `StoreFrame 146 146 (W140)` from
the concrete overwrite, fresh-slot writes and successful `memoGrowAt` models.
The growth branch is the source's guarded fixed-capacity region growth and
rehash, not an assumed endpoint frame. Disjoint record/slot/control reads then
derive full name stores, string slices, pool arrays/PT0/frontiers, PoolOK and
PoolSlKeep. The frame also exposes byte/global and size preservation through
its existing concrete fields. The proof does not invent raw identity for
locations allowed to change.

In the reverse direction, separate schema146 memo frames follow from actual
name constructor frames, reflag writes, pool-copy frames, and concrete
`cp0W`/`alloc0Mem` equations. Both actual allocation choices are covered:
CTL[0] when the current top is persistent, and PT0[0] otherwise. No membership
in `walkMemos` is alleged. The mathematical physical-frame transport consumes
these concrete frames; no frame is an input to the public actual memo calls.

`AguaLArenaNamePromotionMemoCalls` binds the exact generated Fn1310/Fn1311
literals for `pn_find` and `pn_put`, including the actual growth block. Find
returns the current exact model, unchanged caller state and either a typed
miss or exact encoded result. Its sound-hit corollary uses only the INITIAL
physical and semantic memo invariants. Put covers both canonical found flags
supplied by the current probe: found-key overwrite and fresh installation,
with or without successful growth. Each branch returns the exact
`namePromotionMemoBind` and a transparent `NameMemoPutEffect` carrying the
actual overwrite memory or fresh-memory plus optional grow equation. The
write frame follows from that effect.

`pn_find_put_actual` consumes actual current-state find and put invocations
and derives the exact update plus name/slice/pool consequences. This is the
pair required AFTER recursion: it uses the current second probe's slot and
flag, never the earlier slot or an assumed second miss. The hit branch really
updates using `bindFront`. Its key/result are typed input handles; it does not
assume that a recursive call has produced a live semantic result, nor that a
final memory relation holds. Semantic entry construction remains an obligation
of the future recursive proof, using the separate sound-entry bind lemma.

F5-F9 exact record reading, typed checked recursion, literal promote_n/pn_arm
execution decomposition, recursive result construction and actual clear/entry/
level composition remain pending. There is no actual `promote_n` success,
error, sufficient-fuel, physical scratch reset, synchronized full AM/four-store,
compiler/ABI/ISA/native-refinement or full-port claim. All execution,
readiness, proof-acceptance and full-port-completion flags remain false.

The first source-preparation attempt is preserved verbatim with its failure
record. It stopped before creating outputs because the F3 root review stores
its 898-path map in `checked_files` and its count in `checked_inputs`, unlike
the prior review schema. Only this new preparer was corrected; the five proof
sources were unchanged. This was not a compiler or proof failure.
