(** Full cached and computed tiered packed-read error correspondence, including
    source derivation of every minimum-length and eliminated-check obligation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegFrame X64RegisterExit AguaL AguaLErrorFacts
  AguaLCompileExpr AguaLTier AguaLTierIndex AguaLHeapView AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenTierPrefix AguaLGenTierWord AguaLGenTierPacked AguaLGenArray AguaLBceConnect AguaLGenFramedErrorContract AguaLGenAnalysisRules
  AguaLGenNarrowErrorFrames AguaLGenTierErrorFramePrefix.
Import ListNotations X64Words X64 X64RegFrame X64RegisterExit AguaLErrorFacts
  AguaLCompileExpr AguaLTier AguaLTierIndex AguaLHeapView AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenTierPrefix AguaLGenTierWord AguaLGenTierPacked AguaLGenArray AguaLBceConnect AguaLGenFramedErrorContract AguaLGenAnalysisRules
  AguaLGenNarrowErrorFrames AguaLGenTierErrorFramePrefix.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenTierPackedErrorFrames.
Theorem tier_packed_body_exits c w l root a tier i dst fr d r u code :
  FramedErrorCorrect c w l i -> Pre c w l d root dst fr -> Layouts (core c) i -> Analysis c l ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) -> TierLayout (core c) a ->
  WordFacts (core c) w l d (AguaL.tierA a u) -> AguaL.evalE tier l=AguaL.Ok u ->
  regs d r=tierBit u -> ~allowed dst fr r ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> 2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j) ->
  genLd32 (core c) (tdesc r (halvesLength (core c) (AguaL.tier0 a)))
    (tdesc r (wordsBase (core c) (AguaL.tier0 a)))
    (checkPacked c a tier i (2*minimumTier c a)%nat) i (gen c i) dst fr=Some code ->
  RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH P LI Analysis FI SI Layout Array ET Mask Free Failure G.
  pose proof (@minimum_tier c l a u (analysis_minimum Analysis)) as Min0.
  assert (Min : Z.of_nat (2*minimumTier c a)%nat<=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))) by (rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; lia).
  eapply genLd32_error with (n:=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))) (ck:=checkPacked c a tier i (2*minimumTier c a)%nat);
    [exact IH|exact P|exact LI|exact Analysis|exact FI|exact SI|apply tdesc_free; [exact (pre_table_reg P)|exact Free]|
      |pose proof (wordLengthFits Array); unfold wordModulus in *; lia|exact Failure| |exact G].
  - rewrite (@tdesc_half_length (core c) a d r u Layout Mask); exact (halfLengthReads Array).
  - intros j EI Check; eapply analysis_packed; [exact Analysis|exact Min|exact Check|exact ET|exact EI].
Qed.

Theorem gen_packed_constant_error c w l a u i : FramedErrorCorrect c w l i ->
  FramedErrorCorrect c w l (AguaL.Ld32T a (AguaL.Const u) i).
Proof.
  intros IH dst fr d code err G E P [_ [LI _]] Analysis.
  destruct (pre_source P) as [_ [FI Array]]; destruct (pre_registers P) as [_ SI].
  change (WordFacts (core c) w l d (AguaL.tierA a u)) in Array.
  pose proof (analysis_minimum Analysis (AguaL.tierA a u)) as Min0.
  assert (Min : Z.of_nat (2*minimumWords c (AguaL.tierA a u))%nat<=
      2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))))
    by (rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; lia).
  eapply genLd32_error with (ck:=checkPacked c a (AguaL.Const u) i (2*minimumWords c (AguaL.tierA a u))%nat);
    [exact IH|exact P|exact LI|exact Analysis|exact FI|exact SI|apply slot_table_free; exact (pre_table_reg P)|
      exact (halfLengthReads Array)|pose proof (wordLengthFits Array); unfold wordModulus in *; lia| | |exact G].
  - intros j EI; cbn [AguaL.evalE AguaL.bind] in E; rewrite EI in E; eapply packed_error; exact E.
  - intros j EI Check; eapply analysis_packed; [exact Analysis|exact Min|exact Check|reflexivity|exact EI].
Qed.
Theorem gen_packed_dynamic_error c w l a tier i : TierLayout (core c) a -> (forall v,tier<>AguaL.Const v) -> FramedErrorCorrect c w l tier -> FramedErrorCorrect c w l i ->
  FramedErrorCorrect c w l (AguaL.Ld32T a tier i).
Proof.
  intros Layout NC IHT IHI dst fr d code err G E P [LT [LI Ignored]] Analysis.
  destruct (pre_source P) as [FT [FI Array]]; destruct (pre_registers P) as [ST SI].
  rewrite packed_dynamic_code in G by exact NC; unfold packedDynamic in G; destruct (isT (core c) tier) eqn:Cached.
  - destruct (@simple_total tier l (@isT_simple (core c) tier Cached)) as [u ET].
    unfold SelectedFacts in Array; rewrite ET in Array.
    assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; [exact (pre_tier P)|exact Cached|exact ET]).
    assert (Free : ~allowed dst fr RSI) by (eapply cached_pool_free; [exact P|exact Cached]).
    eapply tier_packed_body_exits;
      [exact IHI|exact P|exact LI|exact Analysis|exact FI|exact SI|exact Layout|exact Array|exact ET|exact Mask|exact Free| |exact G].
    intros j EI; cbn [AguaL.evalE] in E; rewrite ET,EI in E; eapply packed_error; exact E.
  - destruct fr as [|temp rest]; [discriminate|].
    destruct (gen c tier temp rest) as [ct|] eqn:GT; [|discriminate].
    destruct (genLd32 (core c) (tdesc temp (halvesLength (core c) (AguaL.tier0 a)))
      (tdesc temp (wordsBase (core c) (AguaL.tier0 a)))
      (checkPacked c a tier i (2*minimumTier c a)%nat) i (gen c i) dst rest) as [body|] eqn:Body; [|discriminate].
    cbn [obind option_map] in G; inversion G; subst code.
    eapply computed_tier_exits; [exact IHT|exact GT|exact P|exact FT|exact ST|exact LT|exact Analysis|].
    intros u dm ET Root Mask; pose proof (pre_drop_scratch P Root) as PM.
    destruct (pre_source PM) as [_ [FIM ArrayM]]; destruct (pre_registers PM) as [_ SIM].
    unfold SelectedFacts in ArrayM; rewrite ET in ArrayM.
    eapply tier_packed_body_exits;
      [exact IHI|exact PM|exact LI|exact Analysis|exact FIM|exact SIM|exact Layout|exact ArrayM|exact ET|exact Mask|
       apply drop_pool_free; exact (pre_distinct P)| |exact Body].
    intros j EI; cbn [AguaL.evalE] in E; rewrite ET,EI in E; eapply packed_error; exact E.
Qed.

Theorem gen_packed_error c w l a tier i : FramedErrorCorrect c w l tier -> FramedErrorCorrect c w l i ->
  FramedErrorCorrect c w l (AguaL.Ld32T a tier i).
Proof.
  destruct tier.
  { intros IHT IHI; apply gen_packed_constant_error,IHI. }
  all: intros IHT IHI dst fr d code err G E P Layout Analysis;
    destruct Layout as [LT [LI Layout]];
    match type of IHT with FramedErrorCorrect _ _ _ ?tier => eapply (@gen_packed_dynamic_error c w l a tier i) end;
    [|discriminate|exact IHT|exact IHI|exact G|exact E|exact P|exact (conj LT (conj LI Layout))|exact Analysis].
  all: cbn [isT] in Layout.
  all: try match type of Layout with (if ?test then _ else _) => destruct test end.
  all: exact Layout.
Qed.
Print Assumptions gen_packed_error.
End AguaLGenTierPackedErrorFrames.

