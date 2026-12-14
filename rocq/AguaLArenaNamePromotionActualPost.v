(** F8 composition candidate. PNActualPost is the exact approved public
    postcondition. PNPhysical is a proof-internal memory-result package;
    it is not an additional premise of actual promote_n/pn_arm correctness.
    The assigned-probe lemma derives the write frame from actual calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCoreGrowth AguaLArenaMemory AguaLArenaHandle
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaPoolGrow0
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical
 AguaLArenaNamePromotionMemoSound AguaLArenaNamePromotionMemoFrames
 AguaLArenaNamePromotionMemoCalls AguaLArenaNamePromotionActualReads
 AguaLArenaTypedNamePromotionExtension AguaLArenaTypedNamePromotionChecked
 AguaLArenaTypedNamePromotionSuccess AguaLArenaTypedNamePromotionArm
 AguaLArenaNamePromotionActualContext AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLCoreGrowth AguaLArenaMemory AguaLArenaHandle
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaPoolGrow0
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical
 AguaLArenaNamePromotionMemoSound AguaLArenaNamePromotionMemoFrames
 AguaLArenaNamePromotionMemoCalls AguaLArenaNamePromotionActualReads
 AguaLArenaTypedNamePromotionExtension AguaLArenaTypedNamePromotionChecked
 AguaLArenaTypedNamePromotionSuccess AguaLArenaTypedNamePromotionArm
 AguaLArenaNamePromotionActualContext.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionActualPost.
Local Opaque word byte U W set64.

Record PNPhysical before after memo final : Prop := {
 pn_physical_stores:NameStores(nStoreGraph after)final;
 pn_physical_slices:NameStringSlices final;
 pn_physical_pool:PoolOK final;
 pn_physical_memo:NamePromotionMemoPhysical final memo;
 pn_physical_keep:PoolSlKeep before final;
 pn_physical_flag:scratchFlag final=scratchFlag before
}.

Record PNActualPost hashes st rank h state values final nextMemo result after afterRank : Prop := {
 pn_actual_values:values=[encode result];
 pn_actual_locals:locals final=locals state;
 pn_actual_semantic:NPromotionPost hashes st rank h nextMemo result after afterRank;
 pn_actual_stores:NameStores(nStoreGraph after)(heap final);
 pn_actual_slices:NameStringSlices(heap final);
 pn_actual_pool:PoolOK(heap final);
 pn_actual_memo:NamePromotionMemoPhysical(heap final)nextMemo;
 pn_actual_keep:PoolSlKeep(heap state)(heap final);
 pn_actual_flag:scratchFlag(heap final)=scratchFlag(heap state)
}.

Lemma pn_physical_initial hashes st rank memo m :
 PNContext hashes st rank memo m -> PNPhysical m st memo m.
Proof.
 intros[WF Fits Strings Stores Slices Pool Physical Sound].
 constructor;try assumption;[apply slkeep_refl|reflexivity].
Qed.

Lemma pn_physical_interner hashes st rank memo view state values final result after :
 PNInternerPost hashes st rank memo view state values final result after ->
 PNPhysical(heap state)after memo(heap final).
Proof.
 intros[Values Locals Checked Context Extension Persistent View Keep Flag].
 destruct Context as[WF Fits Strings Stores Slices Pool Physical Sound].
 constructor;assumption.
Qed.

Lemma pn_physical_trans before middle final middleStore middleMemo after memo :
 PNPhysical before middleStore middleMemo middle -> PNPhysical middle after memo final ->
 PNPhysical before after memo final.
Proof.
 intros[MS ML MP MM FirstKeep FirstFlag][Stores Slices Pool Physical LastKeep LastFlag].
 constructor;try assumption.
 - exact(slkeep_trans before middle final FirstKeep LastKeep).
 - rewrite LastFlag;exact FirstFlag.
Qed.

Lemma pn_actual_physical hashes st rank h state values final nextMemo result after afterRank :
 PNActualPost hashes st rank h state values final nextMemo result after afterRank ->
 PNPhysical(heap state)after nextMemo(heap final).
Proof. intros[Values Locals Semantic Stores Slices Pool Physical Keep Flag];constructor;assumption. Qed.

Lemma pn_actual_context hashes st rank h state values final nextMemo result after afterRank :
 PNActualPost hashes st rank h state values final nextMemo result after afterRank ->
 PNContext hashes after afterRank nextMemo(heap final).
Proof.
 intros[Values Locals Semantic Stores Slices Pool Physical Keep Flag].
 destruct Semantic as[WF Extension Fits Strings Sound Live Persistent Meaning].
 constructor;assumption.
Qed.

(** These two constructors package an already derived computation and its
    memory result. They do not assert that any actual call has those results. *)
Lemma pn_actual_from_outer hashes fuel st rank memo h state values final nextMemo result after :
 PNContext hashes st rank memo(heap state) -> NLive st h ->
 nPromoteChecked hashes fuel memo st h=Some(nextMemo,result,after) ->
 values=[encode result] -> locals final=locals state ->
 PNPhysical(heap state)after nextMemo(heap final) ->
 exists afterRank,PNActualPost hashes st rank h state values final nextMemo result after afterRank.
Proof.
 intros[WF Fits Strings Stores Slices Pool Physical Sound]Live Run Values Locals
  [AfterStores AfterSlices AfterPool AfterPhysical Keep Flag].
 destruct(n_promote_checked_success hashes fuel memo st rank h nextMemo result after
  WF Fits Strings Sound Live Run)as[afterRank Semantic].
 exists afterRank;constructor;assumption.
Qed.

Lemma pn_actual_from_arm hashes fuel st rank memo h state values final nextMemo result after :
 PNContext hashes st rank memo(heap state) -> NLive st h ->
 nPromoteArmChecked hashes fuel memo st h=Some(nextMemo,result,after) ->
 values=[encode result] -> locals final=locals state ->
 PNPhysical(heap state)after nextMemo(heap final) ->
 exists afterRank,PNActualPost hashes st rank h state values final nextMemo result after afterRank.
Proof.
 intros[WF Fits Strings Stores Slices Pool Physical Sound]Live Run Values Locals
  [AfterStores AfterSlices AfterPool AfterPhysical Keep Flag].
 destruct(n_promote_arm_checked_success hashes fuel memo st rank h nextMemo result after
  WF Fits Strings Sound Live Run)as[afterRank Semantic].
 exists afterRank;constructor;assumption.
Qed.

(** The second probe uses the actual post-arm state. Its hit or miss and the
    current-memory model equality are both derived by the reviewed B3 bridge.
    This result changes only the logical memo, never the typed store. *)
Theorem pn_assigned_put_physical before st memo p findFuel putFuel state
 (key result:handle NameKind)probeValues probeMiddle values final :
 lookup p "pn_find"=Some AguaCheckerSourceFn1310 ->
 lookup p "pn_put"=Some AguaCheckerSourceFn1311 ->
 PNPhysical before st memo(heap state) ->
 invoke p(exec p findFuel)"pn_find"[encode key;W 0]state=Ok(probeValues,probeMiddle) ->
 invoke p(exec p putFuel)"pn_put"
  [encode key;W 0;encode result;hd(W 0)probeValues;hd(W 0)(tl probeValues)]
  (setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues)=Ok(values,final) ->
 values=[W 0] /\ locals final=locals(setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues) /\
 PNPhysical before st(namePromotionMemoBind memo key result)(heap final).
Proof.
 intros FindLookup PutLookup[Stores Slices Pool Physical Keep Flag]FindRun PutRun.
 destruct(pn_put_after_assigned_probe p findFuel putFuel state key result probeValues probeMiddle
  values final memo FindLookup PutLookup Physical FindRun PutRun)
 as[found[slot[steps[Shape[Found[Middle[Model[Values[Locals[After[Effect Frame]]]]]]]]]]].
 split;[exact Values|split;[exact Locals|constructor]].
 - exact(name_memo_name_stores(nStoreGraph st)(heap state)(heap final)Frame Stores).
 - exact(name_memo_name_slices(heap state)(heap final)Frame Slices).
 - exact(name_memo_pool_ok(heap state)(heap final)Frame Pool).
 - exact After.
 - exact(slkeep_trans before(heap state)(heap final)Keep
    (name_memo_pool_keep(heap state)(heap final)Frame)).
 - rewrite(proj2(proj2(name_memo_pool_fields(heap state)(heap final)Frame)));exact Flag.
Qed.

End AguaLArenaNamePromotionActualPost.
Print Assumptions AguaLArenaNamePromotionActualPost.pn_physical_initial.
Print Assumptions AguaLArenaNamePromotionActualPost.pn_physical_interner.
Print Assumptions AguaLArenaNamePromotionActualPost.pn_physical_trans.
Print Assumptions AguaLArenaNamePromotionActualPost.pn_actual_physical.
Print Assumptions AguaLArenaNamePromotionActualPost.pn_actual_context.
Print Assumptions AguaLArenaNamePromotionActualPost.pn_actual_from_outer.
Print Assumptions AguaLArenaNamePromotionActualPost.pn_actual_from_arm.
Print Assumptions AguaLArenaNamePromotionActualPost.pn_assigned_put_physical.
