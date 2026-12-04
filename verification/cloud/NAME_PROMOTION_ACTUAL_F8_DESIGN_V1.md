# F8: simultaneous actual name-promotion correctness — proposed source design

This document proposes the next source theorem, not an implementation or checked
proof. F1–F7, existing physical interner results and the actual generated source
remain unchanged. No compiler, kernel, native tool, current proof prefix, object,
process, archive or lock was used. F9 reset/four-store work remains gated.

The intended result is partial correctness of every successful finite actual
`promote_n` or `pn_arm` invocation. Success is the only execution premise. There
is no assumed recursive callback, chosen child endpoint, sufficient fuel,
capacity, final well-formedness or physical frame. Initial semantic and physical
invariants and every helper-code lookup are explicit below.

## Exact public context

The proposed transparent `PNContext hashes st rank memo m` abbreviates precisely:

```
NPromotionWFAt hashes st rank
/\ NStoreNumbersFit st
/\ NStoreStringsValid st
/\ NameStores (nStoreGraph st) m
/\ NameStringSlices m
/\ PoolOK m
/\ NamePromotionMemoPhysical m memo
/\ NamePromotionMemoSound st memo.
```

The first conjunct is the existing eleven-clause promotion invariant, retaining
scratch consistency and scratch-off; it is not full twelve-clause NWFAt and does
not assert freshness across the two cons tables. The fit and string-validity
predicates are separate genuine overlays. The memo is exactly schema146/control140,
with its existing physical codec and semantic soundness; it is not a walkMemo.
The context contains no statement about an eventual execution result.

Proposed `PNCode p growth` is only a conjunction of these21 existing literal or
exact-template lookups, plus the two displayed WordBases facts:

| Name | Exact expected declaration |
|---|---|
| `promote_n` | `AguaCheckerSourceFn1347` |
| `pn_arm` | `AguaCheckerSourceFn1307` |
| `pn_find` | `AguaCheckerSourceFn1310` |
| `pn_put` | `AguaCheckerSourceFn1311` |
| `pi_nanon`, `pi_nnum`, `pi_nstr` | `AguaCheckerSourceFn1280`, `1281`, `1282` respectively |
| `pool_copy0`, `pool_alloc0` | `AguaCheckerSourceFn1314`, `1312` respectively |
| `nanon_find` | `exactNullaryFind 34` |
| `nanon_push` | `exactNullaryPush 33 34 (W 34) growth` |
| `intern_nanon` | `exactNullaryIntern "nanon_find" "nanon_push"` |
| `nnum_find`, `nnum_push` | `exactNumberFind`, `completeNumberPush` |
| `intern_nnum` | `exactNumberIntern "nnum_find" "nnum_push" (W 134217728) (W 2281701376)` |
| `lit_hash`, `limbs_eq` | `exactLitHash`, `exactLimbsEq` |
| `nstr_match` | `exactNameStringMatch "limbs_eq"` |
| `nstr_find`, `nstr_push` | `exactStringFind "nstr_match"`, `completeStringPush` |
| `intern_nstr` | `exactStringIntern "lit_hash" "nstr_find" "nstr_push" (W 67108864) (W 2214592512)` |

The additional facts are
`WordBases (constructorSchema CNum) (W 134217728) (W 2281701376)` and
`WordBases (constructorSchema CStr) (W 67108864) (W 2214592512)`.
The existing nullary theorem accepts the exact growth statement as a parameter
because its actual nullary miss proves that growth branch unreachable. This is
not a callback correctness assumption. A future loaded wrapper must instantiate
that statement with the generated source and discharge each lookup, not infer
that arbitrary programs implement the helpers. No additional opaque hash law is
introduced; the existing physical checked-interner interfaces retain their scope.

## New arm notation and exact goals

A separately named transparent pure helper, proposed `nPromoteArmChecked`, names
the existing view/children/interner portion of F6. It does not test persistence,
probe the original memo key, or insert that key. In equations:

```
arm hashes f memo st h :=
  match nStoreView st h with
  | None => None
  | Some NAnonymous =>
      match nPersistentInternChecked hashes st NAnonymous with
      | Some(r,after) => Some(memo,r,after) | None => None end
  | Some(NString parent bytes) =>
      match nPromoteChecked hashes f memo st parent with
      | Some(midMemo,promoted,middle) =>
          match nPersistentInternChecked hashes middle (NString promoted bytes) with
          | Some(r,after) => Some(midMemo,r,after) | None => None end
      | None => None end
  | Some(NNumber parent number) =>
      [the same equation, using NNumber promoted number]
  end.
```

The public computation equality still uses the unchanged F6 `nPromoteChecked`.
A new unfolding lemma proves that its positive-fuel miss is this arm followed
by `namePromotionMemoBind midMemo original result`. No F6 definition is edited.

The proposed common postcondition `PNActualPost hashes st rank h state values
final nextMemo result after afterRank` expands to exactly:

```
values = [encode result]
/\ locals final = locals state
/\ NPromotionPost hashes st rank h nextMemo result after afterRank
/\ NameStores (nStoreGraph after) (heap final)
/\ NameStringSlices (heap final)
/\ PoolOK (heap final)
/\ NamePromotionMemoPhysical (heap final) nextMemo
/\ PoolSlKeep (heap state) (heap final)
/\ scratchFlag (heap final) = scratchFlag (heap state).
```

`NPromotionPost` is the existing F6 record. It explicitly gives final eleven-WF,
number fit, string validity, memo soundness, live persistent result, canonical
meaning equality, and `NPromotionExtension`: all old views, old derived words,
old ranks, finite-fuel and canonical denotations, scratch tables and typed mode
are preserved. No final property is a public premise.

The proposed simultaneous theorem is the following conjunction for every
interpreter fuel `n`; all other variables are generalized before induction:

```
(forall hashes p growth st rank memo h f state values final,
  PNCode p growth ->
  PNContext hashes st rank memo (heap state) -> NLive st h ->
  invoke p (exec p n) "promote_n" [f; encode h] state = Ok(values,final) ->
  exists nextMemo result after afterRank,
    nPromoteChecked hashes (Z.to_nat(U f)) memo st h
      = Some(nextMemo,result,after) /\
    PNActualPost hashes st rank h state values final
      nextMemo result after afterRank)
/\
(forall hashes p growth st rank memo h f state values final,
  PNCode p growth ->
  PNContext hashes st rank memo (heap state) -> NLive st h ->
  invoke p (exec p n) "pn_arm" [f; encode h] state = Ok(values,final) ->
  exists nextMemo result after afterRank,
    nPromoteArmChecked hashes (Z.to_nat(U f)) memo st h
      = Some(nextMemo,result,after) /\
    PNActualPost hashes st rank h state values final
      nextMemo result after afterRank).
```

The arm theorem can cover a live name of either tier; it reads its actual view
and rebuilds persistently, independently of the outer persistent-input shortcut.
The outer caller specializes it to the observed scratch miss. No `f<>0` premise
is imposed on the arm. Both endpoints return actual derived singleton values,
not an assumed interpretation of `hd` defaults in the raw F7 events.

An empty-memo corollary replaces the soundness premise with
`name_memo_sound_empty`, while retaining the *physical* initial representation of
`namePromotionMemoEmpty`. It does not presume an epoch-clear execution occurred.
A nonvacuous meaning corollary should produce `exists name, nDenote st h=Some name
/\ nDenote after result=Some name`, using initial liveness/rank and F6 canonical
meaning, so the equality is not merely equality of two failed observations.

## Simultaneous induction and branch obligations

Induct on interpreter fuel `n` as a pair of properties, not on the source word
or a guessed execution endpoint. At `n=0`, F7's invoke/body decomposition gives
impossible successful bodies. At `n=S k`, the outer/arm decompositions produce
actual nested `invoke p (exec p k)` events; use the appropriate half of the
induction hypothesis at `k`. This ordinary paired natural induction suffices:
no same-fuel recursive theorem application is needed.

F7 `promote_n_finite_decomposition` separately derives the successful source
fuel guard and exact no-wrap relation
`Z.to_nat(U f)=S(Z.to_nat(U(sub f(W 1))))`.
Only the outer passes `sub f(W 1)` to the arm. The arm passes its unchanged `f`
to the child. Its anonymous branch contains no child, and must retain successful
`f=W0`; string/number at `f=W0` would entail an actual successful zero-fuel child,
which the smaller-fuel outer theorem/decomposition rules out. No source-fuel
bound is silently substituted for interpreter fuel.

1. **Outer persistent input.** Derive the typed tier test from `encode h`, use
   initial liveness, and return unchanged store/memo/heap with reflexive extension
   and PoolSlKeep. The source zero guard has already run.
2. **Outer first memo hit.** `pn_find_actual` derives state identity, singleton
   probe shape and exact memo lookup. The actual checked value load is equated
   to `memoValue` through the actual expression/read equation; soundness supplies
   liveness, persistence and canonical equality. No reader or interner runs.
3. **Outer miss.** F7 `pn_second_probe_saved_call` gives the actual arm event and
   the fresh *second* find/put events with saved original key and arm result.
   Apply the smaller-fuel arm result, then `pn_find_actual` on its successor
   physical memo. It returns either found0 or found1. Both are passed to
   `pn_put_actual`/`pn_find_put_actual`, giving the exact logical bind and write
   frame; never use the first slot or infer a second miss from acyclicity.
   `name_memo_name_stores`, `name_memo_name_slices`, `name_memo_pool_ok/keep` and
   `name_memo_pool_fields` preserve the physical context/flag through insertion.
   Typed state is unchanged by that insertion. Memo soundness follows from the
   derived arm meaning/extension and `name_memo_sound_bind`. The unchanged F6
   success theorem can then supply the complete semantic post from the newly
   proved computation equality.
4. **Arm view dispatch.** Initial NLive yields a typed view. F5 typed physical
   readback and F7 actual checked tag/tier/index events identify the exact branch
   and actual arguments. Administrative local assignments change no heap and
   preserve saved input locals. Contradictory tag branches are eliminated using
   the concrete tag constants; no endpoint or generic reader law is supplied.
5. **Anonymous arm.** Apply `pi_nanon_persistent_success` directly. It derives the
   actual checked persistent interner result, index-zero miss and final stores,
   pool and saved flag. The new memo-frame companion below preserves the memo;
   `name_memo_sound_checked` preserves soundness. Its pure arm equation does not
   consume a recursive child, including at zero remaining source fuel.
6. **String arm.** F5 `pn_arm_string_expr_reads` derives the saved parent and
   complete StringQuery from the actual load events. Initial WF derives child
   liveness. Apply the smaller-fuel outer IH to the actual child event; its
   PoolSlKeep and initial PoolOK transport the *original saved offset/length*
   query. F7 saved-call facts retain the exact payload locals despite recursion.
   Apply `pi_nstr_persistent_success` at the actual successor state with the
   derived live persistent parent. Obtain number/string overlays via
   `n_promotion_checked_state` or the checked-overlay lemmas; payload validity
   comes from `n_store_string_valid` on the original view. Do not claim the
   rebuilt immediate view equals the original: use F6 rebuilt-name meaning and
   the child denotation equality, transported through the interner extension.
7. **Number arm.** F5 `pn_arm_number_expr_reads` plus initial number fit derives
   `value=W(Z.of_nat number)` and `Z.to_nat(U value)=number`. The actual child IH
   gives a persistent live parent, then `pi_nnum_persistent_success` gives the
   exact checked operation. Rewrite `numberQuery` using the derived roundtrip.
   Preserve memo/context as for anonymous; compose child/interner extensions
   and F6 rebuilt-number meaning. There is no modulo-based replacement for an
   unbounded natural payload.

All chain transitions use actual returned states. Old ranks/views/denotations
come from `n_promotion_checked_state` and `n_promotion_extension_trans`; old
physical pool observations come from `slkeep_trans`. Logical memo dependency
soundness and physical memo representation are separate obligations at every
transition. Exact raw scratch-flag words, not just their zero/nonzero boolean,
are preserved through the interner brackets and memo writes.

## Missing lower-level bridges before the mutual proof

These are new lemmas to prove from existing sources, never new premises of the
public theorem. No currently identified obstruction requires weakening F8.

**B1 — whole actual interner memo frames.** Add separately named companions for
all three `pi_n*` calls. Their assumptions are the same initial context/code and
actual success used by the existing success theorem, and they conclude
`MemoFrame namePromotionMemoSchema (heap state) (heap final)` (or directly
physical memo preservation for arbitrary represented `memo`).

- Anonymous/number records already expose the off-interner ConstructorFrame and
  exact restored heap. Compose `name_memo_reflag_frame`,
  `name_memo_constructor_frame`, `name_memo_reflag_frame` and transitivity.
- The string result record omits the off-interner ConstructorFrame even though
  its proof derives one. Keep that record frozen. Reuse its retained actual
  bracket and PiNStrPreparation to call `string_actual_typed` again on the actual
  cleared invocation, deriving the missing frame. Obtain cleared NameStores,
  slices, query and low offset by the same existing reflag/preparation lemmas;
  no eleven-WF is asserted on the temporary cleared store. Combine the retained
  `pi_prepared_frame` using `name_memo_copy_frame`, then clear/constructor/restore
  frames. This derives the memo dependency from actual writes instead of adding
  a final frame assumption. A fresh companion can package the existing success
  record and new frame to avoid exposing internal endpoints to the caller.

**B2 — named pure arm and semantic post.** Prove the unfolding relation with F6
and a pure arm success lemma. Its string/number cases use the already proved F6
child success theorem; its interner cases use checked-state/extension/meaning
lemmas. It gives unchanged-or-child-updated memo before the outer binds the
original key. No duplicate recursive evaluator or changed F6 equations.

**B3 — exact local/read normalization.** Small source lemmas connect the F7
successful memo-value expression to `memoValue`, encoded tier comparison to
`persistent`, and the F7 administrative ready state to F5 reader locals. These
are concrete definitions/actual checked reads; no universal semantic callback.
They also transport state-only heap predicates across `setLoc`/`setLocs`.

**B4 — packaged interner context.** Use B1, each physical success record and
existing checked-overlay/soundness/extension lemmas to return the context needed
by the next actual call. String overlays are conclusions, not additions to the
old theorem. All constructors preserve old typed views/derived words and actual
memo representation; interner appends preserve logical memo soundness.

Suggested bounded implementation order is B1, then B2/B3/B4, then the paired
actual theorem and explicit empty-memo/nonvacuous-denotation corollaries. The
proof may be split into additive modules at those boundaries for review. No
implementation is included in this design packet.

## Scope and source-version gates

The result is name-component successful-run correspondence to the F6 option
model. It does not establish actual success, allocation capacity, totality,
source-error identity, all AM effects, other memo maps/caches/pins, bytes/globals,
complete four-store preservation, physical reset/dropScratch or the final port.
It does not silently adopt upstream PMemoR as the stronger initial sound memo.
F9 and whole-level/list/expression lifting remain separate.

F7's historical805e PersistentOps source/maps stay unchanged. Future F8 complete
maps must use the current proof-only repaired PersistentOps SHA256
`7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349`,
with root repair record
`e20044671cd2777da64d5a5949f243adb52a672b57d082af0df5d6435cad829a`.
Its definitions/statements are unchanged; its new elaboration/kernel acceptance
is not inferred here. This design pins the current source and historical map
separately. No new dependency closure or launch plan is fabricated before code.
All new mathematics still requires source review, actual fresh compilation,
recursive kernel/assumption audit and correspondence review. Full-port remains
false.
