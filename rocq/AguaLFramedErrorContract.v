(** Structural expression-error invariant retaining the actual scratch and
    temporary frame. No failure-state or compiler correspondence is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FrameExit
  AguaL AguaLTemps AguaLCompileExpr AguaLExprFacts AguaLExprContract AguaLExprCorrect.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FrameExit
  AguaLTemps AguaLCompileExpr AguaLExprFacts AguaLExprContract AguaLExprCorrect.
Set Implicit Arguments.
Module AguaLFramedErrorContract.
Definition FramedErrorCorrect ctx w l e := forall k budget d err,
  AguaL.evalE e l=AguaL.Error err -> Pre ctx w l d e k budget ->
  FrameExits (compileE ctx e k) "ca_error"%string (footprint ctx d e k) d.
Theorem child_error_framed ctx w l root e k budget d err suffix :
  FramedErrorCorrect ctx w l e -> AguaL.evalE e l=AguaL.Error err -> Pre ctx w l d root k budget ->
  (tempsE e<=tempsE root)%nat -> Facts ctx w l d e -> Safe ctx w l d e (footprint ctx d root k) ->
  Layouts ctx e -> FrameExits (compileE ctx e k++suffix) "ca_error"%string (footprint ctx d root k) d.
Proof.
  intros IH E P Count F S L; apply frame_exits_suffix; eapply frame_exits_weaken with (A:=footprint ctx d e k).
  - unfold footprint; apply temp_mono; lia.
  - eapply IH; [exact E|]. eapply pre_initial_child; [exact P|lia|lia|exact F|exact S|exact L].
Qed.
Theorem index_error_framed ctx w l root i k budget d err tail (action : word -> AguaL.result word) :
  FramedErrorCorrect ctx w l i -> AguaL.bind (AguaL.evalE i l) action=AguaL.Error err ->
  Pre ctx w l d root k budget -> tempsE root=tempsE i ->
  Facts ctx w l d i -> Safe ctx w l d i (footprint ctx d root k) -> Layouts ctx i ->
  (forall j t,ValueFrame (footprint ctx d root k) d t j -> action j=AguaL.Error err ->
    FrameExits tail "ca_error"%string (footprint ctx d root k) t) ->
  FrameExits (compileE ctx i k++tail) "ca_error"%string (footprint ctx d root k) d.
Proof.
  intros IH Eval P Temp F S L Tail; destruct (AguaL.evalE i l) as [j|error] eqn:E.
  - cbn [AguaL.bind] in Eval.
    assert (PI : Pre ctx w l d i k budget).
    { eapply pre_initial_child; [exact P|lia|rewrite Temp; lia|exact F|exact S|exact L]. }
    pose proof (@compileE_correct ctx w l i k budget d j E PI) as First.
    unfold footprint in First; rewrite <-Temp in First; fold (footprint ctx d root k) in First.
    eapply frame_exits_prefix; [exact First|intros t V; split; [exact (value_frame V)|exact (Tail j t V Eval)]].
  - eapply child_error_framed; [exact IH|exact E|exact P|lia|exact F|exact S|exact L].
Qed.
Print Assumptions index_error_framed.
End AguaLFramedErrorContract.
