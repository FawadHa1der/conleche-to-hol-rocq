(** Tiered length lowering, for cached and computed tiers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaL AguaLCompilerLeaf AguaLCompilerCompose AguaLTemps AguaLCompileExpr
  AguaLArithmetic AguaLHeapView AguaLTier AguaLExprFacts AguaLExprContract.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaLCompilerLeaf AguaLCompilerCompose AguaLTemps AguaLCompileExpr
  AguaLArithmetic AguaLHeapView AguaLTier AguaLExprFacts AguaLExprContract.
Set Implicit Arguments.
Module AguaLExprTierLength.
Theorem length_tier_expression_correct ctx w l a e :
  Correct ctx w l e -> Correct ctx w l (AguaL.Len64T a e).
Proof.
  intros IH k budget d value Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE e l) as [u|err] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval; inversion Eval; subst value.
  destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe];
    destruct (pre_layouts P) as [L Layout].
  unfold SelectedFacts in A; unfold SelectedSafe in Safe; rewrite E in A,Safe.
  cbn [compileE]; destruct (isT ctx e) eqn:Cached.
  - assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; [exact (pre_cached P)|exact Cached|exact E]).
    intros p h pos t K Code Same N; subst t.
    eapply ev_movRM; [eapply segment_instruction; exact Code| |].
    + cbn [machine]; rewrite (@tdesc_word_length ctx a d RSI u Layout Mask); exact (wordLengthReads A).
    + replace (Datatypes.S pos) with (pos+1)%nat by lia; apply N; constructor.
      * apply frame_setReg; unfold scratch; auto.
      * apply putReg_same.
  - assert (Child : Pre ctx w l d e k budget).
    { eapply pre_initial_child; [exact P|lia|reflexivity|exact F|exact S|exact L]. }
    pose proof (IH k budget d u E Child) as Index.
    intros p h pos t K Code Same N; subst t.
    eapply Index; [eapply segment_app_left; exact Code|reflexivity|].
    intros di V.
    pose proof (@segment_app_right p pos (compileE ctx e k) _ Code) as Tail.
    eapply (tierDesc_precise (r:=RAX)); [unfold scratch; auto|eapply segment_app_left; exact Tail|reflexivity|].
    intros dm [FM [Mask Other]].
    assert (Root : Frame (footprint ctx d (AguaL.Len64T a e) k) d dm).
    { eapply frame_empty_right; [exact (value_frame V)|exact FM]. }
    assert (AM : WordFacts ctx w l dm (AguaL.tierA a u)).
    { eapply wordFacts_frame; [exact A|exact Safe|exact Root]. }
    assert (MaskU : regs dm RAX=tierBit u) by (rewrite Mask,(value_rax V); reflexivity).
    pose proof (@segment_app_right p _ (tierDesc RAX) _ Tail) as Read.
    eapply ev_movRM; [eapply segment_instruction; exact Read| |].
    + cbn [machine]; rewrite (@tdesc_word_length ctx a dm RAX u Layout MaskU); exact (wordLengthReads AM).
    + assert (Post : ValueFrame (footprint ctx d (AguaL.Len64T a e) k) d
        (setReg dm RAX (W (Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))))))
        (W (Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))))).
      { constructor; [eapply frame_empty_right; [exact Root|apply frame_setReg; unfold scratch; auto]|apply putReg_same]. }
      specialize (N _ Post); rewrite !List.length_app in N; cbn [tierDesc List.length] in N|-*.
      replace (Datatypes.S (pos+List.length (compileE ctx e k)+1)) with
        (pos+(List.length (compileE ctx e k)+(1+1)))%nat by lia; exact N.
Qed.
Print Assumptions length_tier_expression_correct.
End AguaLExprTierLength.
