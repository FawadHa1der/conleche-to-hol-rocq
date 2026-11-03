(** Cached and recursively generated tier lengths, with register-precise
    masking and actual indexed descriptor reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaL AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLGenPrimitive
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive AguaLCompilerRead.
Import ListNotations X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLGenPrimitive
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive AguaLCompilerRead.
Set Implicit Arguments.
Module AguaLGenTierLength.
Theorem tier_mask_correct r d : Triple (tierDesc r) (fun t=>t=d)
  (fun t=>RegValue (oneReg r) d t r (tierBit (regs d r))).
Proof.
  exact (@aluOp_correct BAnd r (Imm 1) (Bin And (Reg r) (Imm 1)) d (W 1) eq_refl eq_refl).
Qed.
Theorem gen_tier_length_correct c w l a e : TierLayout (core c) a ->
  Correct c w l e -> Correct c w l (AguaL.Len64T a e).
Proof.
  intros Layout IH dst fr d value code G E P; cbn [AguaL.evalE] in E.
  destruct (AguaL.evalE e l) as [u|err] eqn:EE; [|discriminate].
  cbn [AguaL.bind] in E; inversion E; subst value.
  destruct (pre_source P) as [FE Array]; pose proof (pre_registers P) as SE.
  unfold SelectedFacts in Array; rewrite EE in Array.
  cbn [gen] in G; destruct (isT (core c) e) eqn:Cached.
  - inversion G; subst code.
    assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; [exact (pre_tier P)|exact Cached|exact EE]).
    change (Triple [readAny Read64 dst (tdesc RSI (wordsLength (core c) (AguaL.tier0 a)))]
      (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst (AguaL.len64 (AguaL.heap l) (AguaL.tierA a u)))).
    eapply triple_weaken; [intros t Same; exact Same| |eapply readAny_correct].
    + intros t V; eapply rv_weaken; [apply one_allowed|exact V].
    + rewrite (@tdesc_word_length (core c) a d RSI u Layout Mask).
      cbn [readWidth]; rewrite (wordLengthReads Array); apply (f_equal (@Some Z)); symmetry.
      unfold AguaL.len64; rewrite U_W,Z.mod_small; [reflexivity|].
      pose proof (wordLengthFits Array); unfold wordModulus in *; lia.
  - destruct (gen c e dst fr) as [ce|] eqn:GE; [|discriminate].
    cbn [option_map] in G; inversion G; subst code.
    pose proof (IH dst fr d u ce GE EE (pre_initial_child e P FE SE)) as Index.
    eapply triple_bind; [exact Index|]; intros di VI.
    eapply triple_bind with (a:=tierDesc dst); [apply tier_mask_correct|]; intros dm VM.
    assert (Root : RegFrame (allowed dst fr) d dm).
    { eapply frame_continue; [exact (rv_frame VI)|exact (rv_frame VM)|apply one_allowed]. }
    assert (AM : WordFacts (core c) w l dm (AguaL.tierA a u)) by (eapply wordFacts_regFrame; [exact Root|exact (pre_table_reg P)|exact Array]).
    assert (Mask : regs dm dst=tierBit u) by (rewrite (rv_value VM),(rv_value VI); reflexivity).
    change (Triple [readAny Read64 dst (tdesc dst (wordsLength (core c) (AguaL.tier0 a)))]
      (fun t=>t=dm) (fun t=>RegValue (allowed dst fr) d t dst (AguaL.len64 (AguaL.heap l) (AguaL.tierA a u)))).
    eapply triple_weaken; [intros t Same; exact Same| |eapply readAny_correct].
    + intros out V; constructor; [eapply frame_continue; [exact Root|exact (rv_frame V)|apply one_allowed]|exact (rv_value V)].
    + rewrite (@tdesc_word_length (core c) a dm dst u Layout Mask).
      cbn [readWidth]; rewrite (wordLengthReads AM); apply (f_equal (@Some Z)); symmetry.
      unfold AguaL.len64; rewrite U_W,Z.mod_small; [reflexivity|].
      pose proof (wordLengthFits AM); unfold wordModulus in *; lia.
Qed.
Print Assumptions gen_tier_length_correct.
End AguaLGenTierLength.
