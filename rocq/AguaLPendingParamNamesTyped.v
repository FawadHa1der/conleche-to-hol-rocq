(** An independent route from the typed promotion context.
    Equality of finite decoders survives just the flag write.
    This write leaves the scratch tables allocated. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLArenaHandle AguaLArenaNameStores AguaLArenaStoreReflag AguaLArenaNameReflag
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNameRank AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePromotionSuccess
  AguaLArenaNamePromotionActualContext AguaLArenaNamePromotionActualPost
  AguaLArenaNamePromotionActualCorollaries AguaLCheckerNamePromotionReset AguaCheckerNullaryPush.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLArenaHandle AguaLArenaNameStores AguaLArenaStoreReflag AguaLArenaNameReflag
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNameRank AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePromotionSuccess
  AguaLArenaNamePromotionActualContext AguaLArenaNamePromotionActualPost
  AguaLArenaNamePromotionActualCorollaries AguaLCheckerNamePromotionReset.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesTyped.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Definition Before m w := exists hashes st rank memo h,
  w = encode h /\ PNContext hashes st rank memo m /\ NLive st h.
Lemma same_view st on h : persistent h = true ->
  nStoreView (nReflag st on) h = nStoreView st h.
Proof.
  intro Low. unfold nStoreView,nReflag. cbn [nPers nScr nScratchOn].
  rewrite Low. reflexivity.
Qed.
Lemma same_read st rank on fuel h :
  NRankAt st rank -> persistent h = true ->
  nDenoteAux (nReflag st on) fuel h = nDenoteAux st fuel h.
Proof.
  intro Ranked. revert h. induction fuel as [|fuel IH];intros h Low;[reflexivity|].
  cbn [nDenoteAux]. rewrite (same_view _ _ _ Low).
  destruct (nStoreView st h) as [v|] eqn:View;
    [destruct v as [|p bytes|p number]|];try reflexivity.
  - destruct (n_rank_children st rank Ranked h (NString p bytes) View p (or_introl eq_refl))
      as (_ & _ & Lifetime). now rewrite (IH p (Lifetime Low)).
  - destruct (n_rank_children st rank Ranked h (NNumber p number) View p (or_introl eq_refl))
      as (_ & _ & Lifetime). now rewrite (IH p (Lifetime Low)).
Qed.
Lemma kept st rank m h name :
  NRankAt st rank -> NStoreNumbersFit st -> NameStores (nStoreGraph st) m ->
  persistent h = true -> nDenote st h = Some name ->
  Named (reflagMemory m (W 0)) (encode h).
Proof.
  intros Rank Fits Data Low Read. exists (Datatypes.S (nNodeCount st)),name.
  pose proof (typed_name_stores_reflag st m (W 0) Data) as After.
  set (on := negb (X64Words.eqb (W 0) (W 0))) in After.
  rewrite (n_denote_aux_memory (nReflag st on) (reflagMemory m (W 0))
      (Datatypes.S (nNodeCount st)) h Fits After),
    (same_read st rank on (Datatypes.S (nNodeCount st)) h Rank Low). exact Read.
Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Theorem result k fuel w s vs t :
  Before (heap s) w ->
  invoke P (exec P k) "promote_n" [fuel;w] s = Ok (vs,t) ->
  Named (reflagMemory (heap t) (W 0)) (hd (W 0) vs).
Proof.
  intros (hashes & st & rank & memo & h & Eq & Ctx & Live) Run. subst w.
  destruct (promote_n_actual_denotes k hashes P checker_nanon_push_growth
    st rank memo h fuel s vs t checker_promotion_code Ctx Live Run)
    as (memo' & result & after & rank' & Computed & Post & name & BeforeRead & Read).
  destruct Post as [Out _ Semantic Stores _ _ _ _ _]. subst vs.
  destruct Semantic as [WF _ Fits _ _ _ Low _].
  exact (kept after rank' (heap t) result name
    (n_promotion_rank hashes _ _ WF) Fits Stores Low Read).
Qed.
End AguaLPendingParamNamesTyped.
