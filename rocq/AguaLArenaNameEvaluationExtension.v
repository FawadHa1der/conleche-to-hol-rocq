(** Successful finite name evaluations keep their exact result after a
    physical graph extension and when the available recursion fuel grows. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof
  AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend.
Import AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof
  AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend.
Unset Implicit Arguments.
Module AguaLArenaNameEvaluationExtension.
Theorem denote_name_extend before after fuel h n : NameViewsExtend before after ->
  denoteName before fuel h=Some n -> denoteName after fuel h=Some n.
Proof.
  intros Ext; revert h n; induction fuel as [|fuel IH]; intros h n H; [discriminate|].
  cbn [denoteName] in H |- *; destruct (nameView before h) as [node|] eqn:V; [|discriminate].
  rewrite (Ext h node V); destruct node as [|p s|p k]; [exact H| |];
    destruct (denoteName before fuel p) as [parent|] eqn:E; [|discriminate| |discriminate];
    rewrite (IH p parent E); exact H.
Qed.
Theorem denote_name_append graph scratch node dd handle fuel h n :
  denoteName graph fuel h=Some n -> denoteName (appendNameGraph graph scratch node dd handle) fuel h=Some n.
Proof. apply denote_name_extend,name_graph_views_extend,append_name_graph_extend. Qed.
Theorem denote_name_append_more graph scratch node dd handle fuel later h n : (fuel<=later)%nat ->
  denoteName graph fuel h=Some n -> denoteName (appendNameGraph graph scratch node dd handle) later h=Some n.
Proof.
  intros Le H; apply denote_name_append; eapply denote_name_mono; eassumption.
Qed.
Print Assumptions denote_name_append_more.
End AguaLArenaNameEvaluationExtension.
