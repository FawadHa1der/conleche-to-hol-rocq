# F5 name record reader source candidate

This is the F5-only source increment authorized by
`name-promotion-memo-f4-root-source-review-v1.json`
(`87e61b984f48b3110316701924fa82cd2a91b06c114991dba6aa39047b68d6ac`).
It follows the unchanged recursive design and its independent/root reviews.
No compiler, coqdep, kernel, native, HOL, build, prefix or proof lock was used.
All scripts below are proposed source, not accepted proofs.

## Exact scope

Three new companions contain 376 lines and 22 proposed proof scripts:

- `AguaLArenaNamePromotionReadback`: extracts bounded input, narrow shape,
  physical tier, actual nonzero saved flag, literal table-derived tag,
  exact count guard, and all anonymous/string/numeric fields from a live
  physical view. The raw-word roundtrip retains the explicit 32-bit bound.
- `AguaLArenaTypedNamePromotionReaders`: derives that physical view from
  `NameStores` and `nStoreView`. Explicit `NStoreStringsValid` and
  `NameStringSlices` yield a valid live `StringQuery` at the actual stored
  offset and length. Explicit `NStoreNumbersFit` yields both the stored
  word and its exact natural-number roundtrip. The original eleven-clause
  `NPromotionWFAt` supplies child liveness, strict rank and persistent-parent
  lifetime for the two parent-bearing branches. Anonymous has no child.
  A separate mathematical `PoolSlKeep` lemma transports the saved query;
  any future recursive-execution theorem must derive this relation itself.
- `AguaLArenaNamePromotionReaderExpr`: preserves Fn1307's local indices,
  tag-table lookup, shifts, wide-bit-retaining index mask, width/tier/count
  guards, record widths and checked loads. Successful literal reads derive
  the exact query/payload observations. These lemmas do not assume a final
  store, a recursive result or an endpoint frame. They also do not claim
  that every checked load succeeds. A pure source AST audit checks sixteen
  expression/guard subtrees against pinned generated Fn1307. It is not a
  substitute for Rocq parsing or the later complete statement decomposition.

The query uses physical bytes and explicit UTF-8/slice overlays. No equality
between opaque typed hash primitives and physical FNV is asserted. The
reader needs no full SourceStringRecord hash theorem. No full WF is asserted
on the flag-cleared image. No scratch miss, scratch reset, mode normalization,
clear or epoch operation is added. Arbitrary saved flag words remain intact.

## Fuel and remaining composition

These readers are expressions and memory observations, so there is no
interpreter-fuel or source-word-fuel premise to strengthen or identify.
The original `promote_n` zero-fuel guard and its one source-word decrement
before `pn_arm`, unchanged child fuel in `pn_arm`, simultaneous interpreter
fuel induction, actual recursive calls, second memo probe, and actual entry
clear remain F6–F9. Successful-expression hypotheses establish observations
only; they are not totality or successful-recursion oracles.

## Historical source repair and conservative maps

The historical 855 plan and every older plan/pin/control remain byte-for-byte
unchanged. Their `AguaLArenaNameLiveSliceFrame` source pin is
`bccf4d56c8ac60dd1d999ee49ec982baf29b27998cc66a7008d47a109c21dc94`.
The explicitly preserved review snapshot retains those historical bytes.
The current approved source is
`3e78d1fa9113b13d221a9d20afe18c8d2170bdaf3ed6fbe0bbbb7799e35b4d1d`:
only `grow0_name_memory`'s `h` binder became `(h:handle NameKind)`.
That annotation agrees with the existing `nDenoteAux`/memory helper types;
no assertion is made that the old unannotated statement elaborated.

A separate **855 v2** plan/pin pair preserves every row field, import, order
entry and target except this single approved hash. The additive **861 F5**
plan preserves the whole 855 v2 prefix and appends three existing prerequisites
(`HandleWideRead`, `HandleDecodedRead`, `NameRecProjection`) and the three new
modules. The complete candidate has 8,464 local import edges. It is source
metadata only, with no launch request or readiness claim. The separately
frozen694 v2 launch candidate is untouched.

All 1,017 root-reviewed current/historical inputs and extra bound controls
are rehashed before and after preparation, as are all 861 current sources.
Frozen declarations, source snapshots, literal audit and the one-source
historical/current delta are included. Independent source review and all
actual proof/dependency/assumption checks remain outstanding.

`proof_acceptance=false`, `execution_authorization=false`, `ready=false`,
and `full_port_complete=false` throughout.
