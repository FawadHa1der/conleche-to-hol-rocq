# Persistent string promotion source increment

This is source preparation only. The four new modules contain 31 proof scripts;
none has been compiled or kernel checked. The 694-module provisional closure
preserves the complete reviewed 628-module v2 pool/reflag closure, then adds
62 existing prerequisites and four new modules. Actual `coqdep` comparison and
a full recursive kernel check are still required. No launch is authorized here.

`AguaLArenaTypedNamePersistentOps` defines persistent-only lookup, append and
checked interning independently of the existing ordinary interner. A scratch
hit never suppresses a persistent append. The rank update tests liveness in the
original store, preserves old live scratch ranks and gives a fresh persistent
node the old persistent count. Concrete table lemmas derive new/old views,
derived words, capacity, sizes and count changes. The checked flag-image equation
requires persistent children, but no WF or capacity premise on the cleared image.

`AguaLArenaTypedNamePersistentWF` constructs all eleven clauses of
`NPromotionWFAt` after an actual persistent miss, with no scratch-table miss.
It retains both `consS` and scratch-off. Checked hits derive persistence/view
from the original `consP`; checked misses derive the strict capacity test from
the checked result. Cross-tier freshness is intentionally not part of this
eleven-clause theorem. The full twelve-clause `NWFAt` is unchanged.

`AguaLArenaPersistentStringPoolFrame` derives both pool-array and PT0-array
equalities, both frontiers, PoolOK, PoolSlKeep and existing string queries from
the actual string constructor frame. It does not infer byte equality of scratch
NSREC/NSSLOT arrays from that broader constructor frame.

`AguaLArenaPersistentStringPromotion.pi_nstr_persistent_success` starts with
the original eleven-clause invariant, a live persistent parent, full NameStores,
NameStringSlices, PoolOK, a valid StringQuery, exact code lookups/base constants,
and a successful finite actual `pi_nstr` invocation. It derives the original
copy preparation and nested `intern_nstr` invocation, applies the WF-free
`string_actual_typed` bridge to the cleared memory, and restores the identical
arbitrary saved flag word. The transparent result record is exclusively a
conclusion: its calls, checked result, invariant and memory frames are not
premises or postcondition callbacks.

The public result retains the actual optional copy path, complete preparation,
fuel relation, nested bracket, exact off-image checked result, restored typed
store equation, final memory equation, return value and caller locals. It also
derives persistent checked success, eleven-clause WF, the returned view/derived
word, exact typed scratch tables/mode, old-view and derived preservation, full
final NameStores, slices, PoolOK, PoolSlKeep, the original query and copied low
query, and exact saved flag restoration. Grow0 remains only inside the original
preparation's actual copy alternative. No Grow0 claim spans interner counter
writes.

The physical FNV/query relation remains separate from source NameHashPrimitives;
no equality between those hash families or hash injectivity is assumed. The
public parent is already a typed handle; no unbounded raw word is silently
truncated, and no raw-parent corollary is added here.

The old design freeze remains unchanged. Since that design, root preserved the
entire failed 628-module generation and applied seven explicit natural-number
annotations/qualifications across PoolCopy0Loop, PoolCopy0Memory and PoolCopy0.
The new 628 v2 map binds exactly those three changes. This increment consumes
that separate map and records the three current-source differences from the
old design as a contemporaneous addendum, without rewriting old evidence.

Open obligations include actual compilation/kernel verification, recursive
`promoteN` constructing the live persistent parent, synchronized four-store
flags, termination, failure-path restoration, physical scratch reset/drop,
saved-top restoration, scratch-slot generations/epoch wrap, optional stronger
raw scratch byte frames, and compiler/native/full-checker correspondence.
Historical checkpoints and accepted counts are unchanged. All execution,
readiness, proof-acceptance and full-port-completion flags remain false.
