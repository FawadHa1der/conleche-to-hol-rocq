(** Structural compilation of byte, word, ROM and eight-byte block loads.
    Index expressions may be arbitrary; their proved induction hypothesis is
    composed with actual bounds checks and concrete memory reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64Frames
  AguaL AguaLCompilerLeaf AguaLCompilerCompose AguaLTemps AguaLCompileExpr
  AguaLArithmetic AguaLHeapView AguaLExprFacts AguaLExprContract
  AguaLCompilerRead AguaLRomRead AguaLBlockRead AguaLReadTriples.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64Frames
  AguaLCompilerLeaf AguaLCompilerCompose AguaLTemps AguaLCompileExpr
  AguaLArithmetic AguaLHeapView AguaLExprFacts AguaLExprContract
  AguaLCompilerRead AguaLRomRead AguaLBlockRead AguaLReadTriples.
Set Implicit Arguments.
Module AguaLExprReads.
Theorem index_then_correct ctx w l e i k budget d j value tail :
  Correct ctx w l i -> AguaL.evalE i l=AguaL.Ok j -> Pre ctx w l d e k budget ->
  tempsE e=tempsE i -> Facts ctx w l d i -> Safe ctx w l d i (footprint ctx d e k) ->
  Layouts ctx i ->
  (forall t,ValueFrame (footprint ctx d e k) d t j ->
    Triple tail (fun u=>u=t) (fun u=>ValueFrame emptyRegion t u value)) ->
  Triple (compileE ctx i k++tail) (fun t=>t=d)
    (fun t=>ValueFrame (footprint ctx d e k) d t value).
Proof.
  intros IH E P Temp F S L Suffix.
  assert (Child : Pre ctx w l d i k budget).
  { eapply pre_initial_child; [exact P|lia|rewrite Temp; lia|exact F|exact S|exact L]. }
  pose proof (IH k budget d j E Child) as Index.
  unfold footprint in Index; rewrite <-Temp in Index; fold (footprint ctx d e k) in Index.
  intros p h pos t K C Same N; subst t.
  eapply Index; [eapply segment_app_left; exact C|reflexivity|].
  intros t R; eapply Suffix; [exact R|eapply segment_app_right; exact C|reflexivity|].
  intros u Q.
  assert (V : ValueFrame (footprint ctx d e k) d u value).
  { constructor; [eapply frame_empty_right; [exact (value_frame R)|exact (value_frame Q)]|exact (value_rax Q)]. }
  specialize (N u V); rewrite List.length_app in N.
  replace (pos+List.length (compileE ctx i k)+List.length tail)%nat with
    (pos+(List.length (compileE ctx i k)+List.length tail))%nat by lia; exact N.
Qed.
Theorem byte_expression_correct ctx w l a i :
  Correct ctx w l i -> Correct ctx w l (AguaL.Ld8 a i).
Proof.
  intros IH k budget d value Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE i l) as [j|err] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval.
  destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_then_correct; [exact IH|exact E|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros t R.
  rewrite ldByte_checked; eapply byte_read_triple.
  - eapply byteFacts_frame; [exact A|exact Safe|exact (value_frame R)].
  - reflexivity.
  - reflexivity.
  - rewrite (value_rax R); exact Eval.
Qed.
Theorem word_expression_correct ctx w l a i :
  Correct ctx w l i -> Correct ctx w l (AguaL.Ld64 a i).
Proof.
  intros IH k budget d value Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE i l) as [j|err] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval.
  destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_then_correct; [exact IH|exact E|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros t R.
  rewrite ldWord_checked; eapply word_read_triple.
  - eapply wordFacts_frame; [exact A|exact Safe|exact (value_frame R)].
  - reflexivity.
  - reflexivity.
  - rewrite (value_rax R); exact Eval.
Qed.
Theorem rom_expression_correct ctx w l xs i :
  Correct ctx w l i -> Correct ctx w l (AguaL.Ldc xs i).
Proof.
  intros IH k budget d value Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE i l) as [j|err] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval.
  destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_then_correct; [exact IH|exact E|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros t R.
  change (Triple (romReadCode ctx xs) (fun u=>u=t) (fun u=>ValueFrame emptyRegion t u value)).
  eapply rom_read_triple.
  - eapply romFacts_frame; [exact A|exact Safe|exact (value_frame R)].
  - rewrite (value_rax R); exact Eval.
Qed.
Theorem block_expression_correct ctx w l s i :
  Correct ctx w l i -> Correct ctx w l (AguaL.Ld8x8 s i).
Proof.
  intros IH k budget d value Eval P.
  cbn [AguaL.evalE] in Eval; destruct (AguaL.evalE i l) as [j|err] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval.
  destruct (pre_facts P) as [F A]; destruct (pre_safe P) as [S Safe].
  cbn [compileE]; eapply index_then_correct; [exact IH|exact E|exact P|reflexivity|exact F|exact S|exact (pre_layouts P)|].
  intros t R.
  change (Triple (byteBlockCode ctx s) (fun u=>u=t) (fun u=>ValueFrame emptyRegion t u value)).
  eapply block_read_triple.
  - eapply sourceFacts_frame; [exact A|exact Safe|exact (value_frame R)].
  - rewrite (value_rax R); exact Eval.
Qed.
Print Assumptions block_expression_correct.
End AguaLExprReads.
