(** Error simulation uses the same ordinary memory and layout invariant as
    successful evaluation. Its conclusion is an actual jump to ca_error. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64ExitHoare
  AguaL AguaLTemps AguaLCompileExpr AguaLExprFacts AguaLExprContract AguaLExprCorrect.
Import ListNotations X64Words X64 X64Hoare X64Frames X64ExitHoare
  AguaLTemps AguaLCompileExpr AguaLExprFacts AguaLExprContract AguaLExprCorrect.
Set Implicit Arguments.
Module AguaLExprErrorContract.
Definition ErrorCorrect ctx w l e := forall k budget d err,
  AguaL.evalE e l=AguaL.Error err -> Pre ctx w l d e k budget ->
  Exits (compileE ctx e k) "ca_error"%string (fun t=>t=d).
Theorem child_error_exits ctx w l root e k budget d err suffix :
  ErrorCorrect ctx w l e -> AguaL.evalE e l=AguaL.Error err -> Pre ctx w l d root k budget ->
  (tempsE e<=tempsE root)%nat -> Facts ctx w l d e -> Safe ctx w l d e (footprint ctx d root k) ->
  Layouts ctx e -> Exits (compileE ctx e k++suffix) "ca_error"%string (fun t=>t=d).
Proof.
  intros IH E P Count F S L; apply exits_suffix; eapply IH; [exact E|].
  eapply pre_initial_child; [exact P|lia|lia|exact F|exact S|exact L].
Qed.
Theorem index_error_exits ctx w l root i k budget d err tail (action : word -> AguaL.result word) :
  ErrorCorrect ctx w l i -> AguaL.bind (AguaL.evalE i l) action=AguaL.Error err ->
  Pre ctx w l d root k budget -> tempsE root=tempsE i ->
  Facts ctx w l d i -> Safe ctx w l d i (footprint ctx d root k) -> Layouts ctx i ->
  (forall j t,ValueFrame (footprint ctx d root k) d t j -> action j=AguaL.Error err ->
    Exits tail "ca_error"%string (fun u=>u=t)) ->
  Exits (compileE ctx i k++tail) "ca_error"%string (fun t=>t=d).
Proof.
  intros IH Eval P Temp F S L Tail; destruct (AguaL.evalE i l) as [j|error] eqn:E.
  - cbn [AguaL.bind] in Eval.
    assert (PI : Pre ctx w l d i k budget).
    { eapply pre_initial_child; [exact P|lia|rewrite Temp; lia|exact F|exact S|exact L]. }
    pose proof (@compileE_correct ctx w l i k budget d j E PI) as First.
    unfold footprint in First; rewrite <-Temp in First; fold (footprint ctx d root k) in First.
    eapply exits_prefix; [exact First|intros t V; exact (Tail j t V Eval)].
  - eapply child_error_exits; [exact IH|exact E|exact P|lia|exact F|exact S|exact L].
Qed.
End AguaLExprErrorContract.
