(** Composition of tier/index scheduling with concrete word and half-word
    reads. Descriptor adjacency is used only to derive actual addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64Frames
  AguaL AguaLCompilerLeaf AguaLCompilerCompose AguaLTemps AguaLCompileExpr
  AguaLArithmetic AguaLHeapView AguaLTier AguaLExprFacts AguaLExprContract
  AguaLCompilerRead AguaLReadTriples AguaLExprReads AguaLTierIndex.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64Frames
  AguaLCompilerLeaf AguaLCompilerCompose AguaLTemps AguaLCompileExpr
  AguaLArithmetic AguaLHeapView AguaLTier AguaLExprFacts AguaLExprContract
  AguaLCompilerRead AguaLReadTriples AguaLExprReads AguaLTierIndex.
Set Implicit Arguments.
Module AguaLExprTierReads.
Lemma compile_word_tier ctx a t i k : compileE ctx (AguaL.Ld64T a t i) k=
  tierPrefix ctx t i k++ldWord (tdesc (tierReg ctx t) (wordsLength ctx (AguaL.tier0 a)))
    (tdesc (tierReg ctx t) (wordsBase ctx (AguaL.tier0 a))).
Proof. cbn [compileE]; unfold tierPrefix,tierReg; destruct (isT ctx t); [reflexivity|apply app_assoc]. Qed.
Lemma compile_half_tier ctx a t i high k : compileE ctx (AguaL.Ld32H a t i high) k=
  tierPrefix ctx t i k++ld32hCode RAX RCX RAX (tdesc (tierReg ctx t) (wordsLength ctx (AguaL.tier0 a)))
    (tdesc (tierReg ctx t) (wordsBase ctx (AguaL.tier0 a))) high.
Proof. cbn [compileE]; unfold tierPrefix,tierReg; destruct (isT ctx t); [reflexivity|apply app_assoc]. Qed.
Lemma compile_packed_tier ctx a t i k : (forall c,t<>AguaL.Const c) ->
  compileE ctx (AguaL.Ld32T a t i) k=
  tierPrefix ctx t i k++ld32Code RAX RCX RAX (tdesc (tierReg ctx t) (halvesLength ctx (AguaL.tier0 a)))
    (tdesc (tierReg ctx t) (wordsBase ctx (AguaL.tier0 a))).
Proof.
  intro NC; cbn [compileE]; unfold tierPrefix,tierReg; destruct (isT ctx t); [reflexivity|].
  destruct t; try (exfalso; eapply NC; reflexivity); apply app_assoc.
Qed.
Theorem tier_then_correct ctx w l e t i k budget d u j value tail :
  Correct ctx w l t -> Correct ctx w l i ->
  AguaL.evalE t l=AguaL.Ok u -> AguaL.evalE i l=AguaL.Ok j ->
  Pre ctx w l d e k budget -> tempsE e=tierTemps t i ->
  Facts ctx w l d t -> Facts ctx w l d i ->
  Safe ctx w l d t (footprint ctx d e k) -> Safe ctx w l d i (footprint ctx d e k) ->
  Layouts ctx t -> Layouts ctx i ->
  (forall x,Frame (footprint ctx d e k) d x -> regs x RAX=j -> regs x (tierReg ctx t)=tierBit u ->
    Triple tail (fun y=>y=x) (fun y=>ValueFrame emptyRegion x y value)) ->
  Triple (tierPrefix ctx t i k++tail) (fun x=>x=d)
    (fun x=>ValueFrame (footprint ctx d e k) d x value).
Proof.
  intros IHT IHI ET EI P Temp FT FI ST SI LT LI Suffix.
  pose proof (@tier_index_correct ctx w l e t i k budget d u j IHT IHI ET EI P Temp FT FI ST SI LT LI) as Prefix.
  intros p h pos x K C Same N; subst x.
  eapply Prefix; [eapply segment_app_left; exact C|reflexivity|].
  intros x [F [Index Mask]].
  eapply Suffix; [exact F|exact Index|exact Mask|eapply segment_app_right; exact C|reflexivity|].
  intros y V.
  assert (Post : ValueFrame (footprint ctx d e k) d y value).
  { constructor; [eapply frame_empty_right; [exact F|exact (value_frame V)]|exact (value_rax V)]. }
  specialize (N y Post); rewrite List.length_app in N.
  replace (pos+List.length (tierPrefix ctx t i k)+List.length tail)%nat with
    (pos+(List.length (tierPrefix ctx t i k)+List.length tail))%nat by lia; exact N.
Qed.
Theorem word_tier_expression_correct ctx w l a t i :
  Correct ctx w l t -> Correct ctx w l i -> Correct ctx w l (AguaL.Ld64T a t i).
Proof.
  intros IHT IHI k budget d value Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE t l) as [u|err] eqn:ET; [|discriminate].
  cbn [AguaL.bind] in Eval; destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in Eval.
  destruct (pre_facts P) as [FT [FI A]]; destruct (pre_safe P) as [ST [SI Safe]];
    destruct (pre_layouts P) as [LT [LI Layout]].
  unfold SelectedFacts in A; unfold SelectedSafe in Safe; rewrite ET in A,Safe.
  rewrite compile_word_tier; eapply tier_then_correct;
    [exact IHT|exact IHI|exact ET|exact EI|exact P|reflexivity|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI|].
  intros x F Index Mask; rewrite ldWord_checked; eapply word_read_triple.
  - eapply wordFacts_frame; [exact A|exact Safe|exact F].
  - apply tdesc_word_length; assumption.
  - apply tdesc_word_base; assumption.
  - rewrite Index; exact Eval.
Qed.
Theorem half_tier_expression_correct ctx w l a t i high :
  Correct ctx w l t -> Correct ctx w l i -> Correct ctx w l (AguaL.Ld32H a t i high).
Proof.
  intros IHT IHI k budget d value Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE t l) as [u|err] eqn:ET; [|discriminate].
  cbn [AguaL.bind] in Eval; destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in Eval.
  destruct (pre_facts P) as [FT [FI A]]; destruct (pre_safe P) as [ST [SI Safe]];
    destruct (pre_layouts P) as [LT [LI Layout]].
  unfold SelectedFacts in A; unfold SelectedSafe in Safe; rewrite ET in A,Safe.
  rewrite compile_half_tier; eapply tier_then_correct;
    [exact IHT|exact IHI|exact ET|exact EI|exact P|reflexivity|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI|].
  intros x F Index Mask; rewrite ld32h_checked; eapply half_read_triple.
  - eapply wordFacts_frame; [exact A|exact Safe|exact F].
  - apply tdesc_word_length; assumption.
  - apply tdesc_word_base; assumption.
  - rewrite Index; exact Eval.
Qed.
Theorem packed_tier_expression_correct ctx w l a t i :
  Correct ctx w l t -> Correct ctx w l i -> Correct ctx w l (AguaL.Ld32T a t i).
Proof.
  intros IHT IHI k budget d value Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE t l) as [u|err] eqn:ET; [|discriminate].
  cbn [AguaL.bind] in Eval; destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in Eval.
  destruct (pre_facts P) as [FT [FI A]]; destruct (pre_safe P) as [ST [SI Safe]];
    destruct (pre_layouts P) as [LT [LI Layout]].
  unfold SelectedFacts in A; unfold SelectedSafe in Safe; rewrite ET in A,Safe.
  destruct t eqn:Shape.
  { cbn [AguaL.evalE] in ET; inversion ET; subst u.
    cbn [compileE isT]; eapply index_then_correct;
      [exact IHI|exact EI|exact P|reflexivity|exact FI|exact SI|exact LI|].
    intros x R; rewrite ld32_checked; eapply packed_read_triple.
    + eapply wordFacts_frame; [exact A|exact Safe|exact (value_frame R)].
    + reflexivity.
    + reflexivity.
    + rewrite (value_rax R); exact Eval. }
  all: rewrite compile_packed_tier by discriminate;
    eapply tier_then_correct;
    [exact IHT|exact IHI|exact ET|exact EI|exact P|reflexivity|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI|];
    intros x F Index Mask; rewrite ld32_checked; eapply packed_read_triple.
  all: try (eapply wordFacts_frame; [exact A|exact Safe|exact F]);
    try (rewrite Index; exact Eval).
  all: cbn [isT] in Layout.
  all: try match type of Layout with (if ?test then _ else _) => destruct test end.
  all: first [apply tdesc_half_length; [exact Layout|exact Mask] | apply tdesc_word_base; [exact Layout|exact Mask]].
Qed.
Print Assumptions packed_tier_expression_correct.
End AguaLExprTierReads.
