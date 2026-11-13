(** Extending the physical name stores preserves every already interpreted
    level, including parameter leaves, under the final heap name decoder. *)
From ConLeche Require Import AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaNameDenotation AguaLArenaNameGraphExtension AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaNameMemoryExtension.
Import AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaNameDenotation
  AguaLArenaNameGraphExtension AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaNameMemoryExtension.
Unset Implicit Arguments.
Module AguaLArenaNamedLevelExtension.
Theorem named_level_evaluation_extend N before after graph :
  (forall h n,before h=Some n -> after h=Some n) -> forall fuel h tree,
  denoteLevel N before graph fuel h=Some tree -> denoteLevel N after graph fuel h=Some tree.
Proof.
  intros Extend fuel; induction fuel as [|fuel IH]; intros h tree E; [discriminate|].
  cbn [denoteLevel] in *; destruct (levelView graph h) as [[node d]|]; [|discriminate].
  destruct node as [|u|u v|u v|n]; [exact E| | | |].
  - destruct (denoteLevel N before graph fuel u) as [a|] eqn:A; [|discriminate].
    rewrite (IH u a A); exact E.
  - destruct (denoteLevel N before graph fuel u) as [a|] eqn:A; [|discriminate].
    destruct (denoteLevel N before graph fuel v) as [b|] eqn:B; [|discriminate].
    rewrite (IH u a A),(IH v b B); exact E.
  - destruct (denoteLevel N before graph fuel u) as [a|] eqn:A; [|discriminate].
    destruct (denoteLevel N before graph fuel v) as [b|] eqn:B; [|discriminate].
    rewrite (IH u a A),(IH v b B); exact E.
  - destruct (before n) as [a|] eqn:A; [|discriminate].
    rewrite (Extend n a A); exact E.
Qed.
Theorem named_level_memory_evaluation before after m mf graph namesFuel levelFuel h tree :
  NameStores before m -> NameStores after mf -> NameViewsExtend before after ->
  denoteLevel nameTree (denoteMemoryName m namesFuel) graph levelFuel h=Some tree ->
  denoteLevel nameTree (denoteMemoryName mf namesFuel) graph levelFuel h=Some tree.
Proof.
  intros Before After Views; apply named_level_evaluation_extend; intros key name E.
  exact (name_memory_extend before after m mf namesFuel key name Before After Views E).
Qed.
Theorem named_level_extension before after m mf graph fuel h tree :
  NameStores before m -> NameStores after mf -> NameViewsExtend before after ->
  LevelDenotes nameTree (denoteMemoryName m fuel) graph h tree ->
  LevelDenotes nameTree (denoteMemoryName mf fuel) graph h tree.
Proof.
  intros Before After Views D; eapply level_denotes_extend; [|intros x n d V;exact V|exact D].
  intros x n E; exact (name_memory_extend before after m mf fuel x n Before After Views E).
Qed.
Print Assumptions named_level_extension.
Print Assumptions named_level_memory_evaluation.
End AguaLArenaNamedLevelExtension.
