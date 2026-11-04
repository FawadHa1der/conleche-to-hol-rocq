(** Exact source call equations used by physical argument/callee/result
    composition. The source caller keeps its locals until result copying. *)
From ConLeche Require Import AguaL.
Set Implicit Arguments.
Module AguaLCallSource.
Theorem call_source_success p fuel xs f args fd l vs signal t : AguaL.lookup p f=Some fd ->
  AguaL.evalArgs args l=AguaL.Ok vs ->
  AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))=AguaL.Ok (signal,t) ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Call xs f args) l=
    AguaL.Ok (AguaL.Normal,AguaL.setLocs (AguaL.State (AguaL.heap t) (AguaL.locals l)) xs (AguaL.retVal signal)).
Proof. intros Lookup Args Body; cbn [AguaL.step]; rewrite Args; unfold AguaL.bind,AguaL.invoke; rewrite Lookup,Body; reflexivity. Qed.
Theorem call_source_error p fuel xs f args fd l vs err : AguaL.lookup p f=Some fd ->
  AguaL.evalArgs args l=AguaL.Ok vs ->
  AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))=AguaL.Error err ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Call xs f args) l=AguaL.Error err.
Proof. intros Lookup Args Body; cbn [AguaL.step]; rewrite Args; unfold AguaL.bind,AguaL.invoke; rewrite Lookup,Body; reflexivity. Qed.
Theorem call_source_argument_error p fuel xs f args l err : AguaL.evalArgs args l=AguaL.Error err ->
  AguaL.step p (AguaL.exec p fuel) (AguaL.Call xs f args) l=AguaL.Error err.
Proof. intro Args; cbn [AguaL.step]; rewrite Args; reflexivity. Qed.
Print Assumptions call_source_success.
End AguaLCallSource.
