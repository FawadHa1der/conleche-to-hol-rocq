(** Argument and invoked-body failures propagate before the source tail
    Return, with the precise original error value. *)
From ConLeche Require Import AguaL AguaLCallSource.
Import AguaLCallSource.
Set Implicit Arguments.
Module AguaLTailSourceErrors.
Lemma sequence_source_error p fuel a b l err : AguaL.step p (AguaL.exec p fuel) a l=AguaL.Error err ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Seq a b) l=AguaL.Error err.
Proof. intro Run; cbn [AguaL.step]; rewrite Run; reflexivity. Qed.
Theorem tail_source_error p fuel xs f args es fd l vs err : AguaL.lookup p f=Some fd -> AguaL.evalArgs args l=AguaL.Ok vs ->
  AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))=AguaL.Error err ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)) l=AguaL.Error err.
Proof. intros Lookup Args Body; apply sequence_source_error; eapply call_source_error; eauto. Qed.
Theorem tail_source_argument_error p fuel xs f args es l err : AguaL.evalArgs args l=AguaL.Error err ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)) l=AguaL.Error err.
Proof. intro Args; apply sequence_source_error; apply call_source_argument_error,Args. Qed.
Print Assumptions tail_source_error.
End AguaLTailSourceErrors.
