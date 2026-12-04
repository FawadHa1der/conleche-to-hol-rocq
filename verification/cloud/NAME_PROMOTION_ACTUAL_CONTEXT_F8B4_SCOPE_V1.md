# F8-B4 actual interner context

The additive `AguaLArenaNamePromotionActualContext.v` exposes the eight initial
context fields and 21 exact helper lookups plus two WordBases facts approved in
the F8 design. The context contains the existing eleven-clause promotion WF,
number fit, valid strings, physical name stores/slices/pool, represented name
memo, and semantic memo soundness. It assumes no eventual endpoint or frame.

Three successful-call lemmas derive a complete successor context for actual
`pi_nanon`, `pi_nnum`, and `pi_nstr` invocations. Each obtains its physical success
record and memo preservation from frozen B1. The checked persistent operation,
old-view/derived/rank/meaning extension, number/string overlays and semantic memo
soundness then follow from the existing checked-state and memo-soundness lemmas.
The result also retains exact singleton return values, caller-local restoration,
the persistent returned view, PoolSlKeep, and the original raw scratch-flag word.
Neither final WF nor final stores, pool, memo representation or frames are inputs.

The number query remains `NNumber parent (Z.to_nat (U num))`; the later actual
number-reader roundtrip must establish agreement with the original stored natural
payload. The string lemma requires the actual input StringQuery and derives its
payload-validity overlay from that query. These local interner results do not
assume or establish the recursive child's endpoint. The actual simultaneous
`promote_n`/`pn_arm` theorem and its corollaries remain subsequent work.

The complete source-only map adds this one module to the frozen B2/B3 map of
874 modules, preserving all earlier rows, order and targets. PersistentOps stays
at the separately reviewed current 7c source. Four generated source labels are
checked through exact retained repository snapshots; no live prefix is read.
Lexical, import, dependency and hash checks are not elaboration or kernel proof.
All prior frozen sources/maps stay unchanged. Source acceptance, execution,
recursive F8, F9 reset, four-store lifting and full-port completion are not claimed.
