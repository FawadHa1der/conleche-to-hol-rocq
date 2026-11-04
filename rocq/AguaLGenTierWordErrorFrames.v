(** Full cached and computed tiered-word error correspondence, including
    source derivation of every minimum-length and eliminated-check obligation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegFrame X64RegisterExit AguaL AguaLErrorFacts
  AguaLCompileExpr AguaLTier AguaLTierIndex AguaLHeapView AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenTierPrefix AguaLGenTierWord AguaLBceConnect AguaLGenFramedErrorContract AguaLGenAnalysisRules
  AguaLGenLoadErrorFrames AguaLGenTierErrorFramePrefix.
Import ListNotations X64Words X64 X64RegFrame X64RegisterExit AguaLErrorFacts
  AguaLCompileExpr AguaLTier AguaLTierIndex AguaLHeapView AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenTierPrefix AguaLGenTierWord AguaLBceConnect AguaLGenFramedErrorContract AguaLGenAnalysisRules
  AguaLGenLoadErrorFrames AguaLGenTierErrorFramePrefix.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenTierWordErrorFrames.
Theorem tier_word_body_exits c w l root a tier i dst fr d r u code :
  FramedErrorCorrect c w l i -> Pre c w l d root dst fr -> Layouts (core c) i -> Analysis c l ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) -> TierLayout (core c) a ->
  WordFacts (core c) w l d (AguaL.tierA a u) -> AguaL.evalE tier l=AguaL.Ok u ->
  regs d r=tierBit u -> ~allowed dst fr r ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j) ->
  genLd (core c) (tdesc r (wordsLength (core c) (AguaL.tier0 a)))
    (tdesc r (wordsBase (core c) (AguaL.tier0 a))) false (minimumTier c a)
    (checkTier c a tier i (minimumTier c a)) i (gen c i) dst fr=Some code ->
  RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH P LI Analysis FI SI Layout Array ET Mask Free Failure G.
  pose proof (@minimum_tier c l a u (analysis_minimum Analysis)) as Min.
  eapply genLd_error with (n:=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))) (isByte:=false) (mn:=minimumTier c a) (ck:=checkTier c a tier i (minimumTier c a));
    [exact IH|exact P|exact LI|exact Analysis|exact FI|exact SI|apply tdesc_free; [exact (pre_table_reg P)|exact Free]|
      |pose proof (wordLengthFits Array); unfold wordModulus in *; lia|exact Min|exact Failure| |exact G].
  - rewrite (@tdesc_word_length (core c) a d r u Layout Mask); exact (wordLengthReads Array).
  - intros j EI Check; eapply analysis_tier; [exact Analysis|exact Min|exact Check|exact ET|exact EI].
Qed.
Theorem gen_tier_word_error c w l a tier i : FramedErrorCorrect c w l tier -> FramedErrorCorrect c w l i ->
  FramedErrorCorrect c w l (AguaL.Ld64T a tier i).
Proof.
  intros IHT IHI dst fr d code err G E P [LT [LI Layout]] Analysis.
  destruct (pre_source P) as [FT [FI Array]]; destruct (pre_registers P) as [ST SI].
  cbn [gen] in G; destruct (isT (core c) tier) eqn:Cached.
  - destruct (@simple_total tier l (@isT_simple (core c) tier Cached)) as [u ET].
    unfold SelectedFacts in Array; rewrite ET in Array.
    assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; [exact (pre_tier P)|exact Cached|exact ET]).
    assert (Free : ~allowed dst fr RSI) by (eapply cached_pool_free; [exact P|exact Cached]).
    eapply tier_word_body_exits;
      [exact IHI|exact P|exact LI|exact Analysis|exact FI|exact SI|exact Layout|exact Array|exact ET|exact Mask|exact Free| |exact G].
    intros j EI; cbn [AguaL.evalE] in E; rewrite ET,EI in E; eapply word_error; exact E.
  - destruct fr as [|temp rest]; [discriminate|].
    destruct (gen c tier temp rest) as [ct|] eqn:GT; [|discriminate].
    destruct (genLd (core c) (tdesc temp (wordsLength (core c) (AguaL.tier0 a)))
      (tdesc temp (wordsBase (core c) (AguaL.tier0 a))) false (minimumTier c a)
      (checkTier c a tier i (minimumTier c a)) i (gen c i) dst rest) as [body|] eqn:Body; [|discriminate].
    cbn [obind option_map] in G; inversion G; subst code.
    eapply computed_tier_exits; [exact IHT|exact GT|exact P|exact FT|exact ST|exact LT|exact Analysis|].
    intros u dm ET Root Mask; pose proof (pre_drop_scratch P Root) as PM.
    destruct (pre_source PM) as [_ [FIM ArrayM]]; destruct (pre_registers PM) as [_ SIM].
    unfold SelectedFacts in ArrayM; rewrite ET in ArrayM.
    eapply tier_word_body_exits;
      [exact IHI|exact PM|exact LI|exact Analysis|exact FIM|exact SIM|exact Layout|exact ArrayM|exact ET|exact Mask|
       apply drop_pool_free; exact (pre_distinct P)| |exact Body].
    intros j EI; cbn [AguaL.evalE] in E; rewrite ET,EI in E; eapply word_error; exact E.
Qed.
Print Assumptions gen_tier_word_error.
End AguaLGenTierWordErrorFrames.
