(** The independently defined finite graph evaluator is sound, complete for
    finite level trees and deterministic. None of these facts require an
    arena interpretation axiom or a totality assumption for cyclic graphs. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaLevelGraph AguaLArenaLevelDenotation.
Import X64Words AguaLArenaLevelGraph AguaLArenaLevelDenotation.
Unset Implicit Arguments.
Module AguaLArenaLevelDenotationProof.
Fixpoint treeDepth N (t:levelTree N) : nat := match t with
| TreeZero | TreeParam _=>1
| TreeSucc a=>Datatypes.S (treeDepth N a)
| TreeMax a b | TreeIMax a b=>Datatypes.S (Nat.max (treeDepth N a) (treeDepth N b)) end.
Theorem denote_level_sound N names graph fuel h a :
  denoteLevel N names graph fuel h=Some a -> LevelDenotes N names graph h a.
Proof.
  revert h a; induction fuel as [|fuel IH]; intros h a H; [discriminate|].
  cbn [denoteLevel] in H; destruct (levelView graph h) as [[node d]|] eqn:V; [|discriminate].
  destruct node as [|u|u v|u v|n].
  - inversion H; subst; eapply denotes_zero; exact V.
  - destruct (denoteLevel N names graph fuel u) as [b|] eqn:E; [|discriminate].
    inversion H; subst; eapply denotes_succ; [exact V|now apply IH].
  - destruct (denoteLevel N names graph fuel u) as [b|] eqn:E; [|discriminate].
    destruct (denoteLevel N names graph fuel v) as [c|] eqn:F; [|discriminate].
    inversion H; subst; eapply denotes_max; [exact V|now apply IH|now apply IH].
  - destruct (denoteLevel N names graph fuel u) as [b|] eqn:E; [|discriminate].
    destruct (denoteLevel N names graph fuel v) as [c|] eqn:F; [|discriminate].
    inversion H; subst; eapply denotes_imax; [exact V|now apply IH|now apply IH].
  - destruct (names n) as [b|] eqn:E; [|discriminate].
    inversion H; subst; eapply denotes_param; eassumption.
Qed.
Theorem denote_level_complete N names graph h a : LevelDenotes N names graph h a ->
  forall fuel,(treeDepth N a<=fuel)%nat -> denoteLevel N names graph fuel h=Some a.
Proof.
  intros D; induction D; intros fuel Bound; destruct fuel as [|fuel];
    cbn [treeDepth] in Bound; try lia; cbn [denoteLevel]; rewrite H.
  - reflexivity.
  - rewrite IHD by lia; reflexivity.
  - rewrite IHD1,IHD2; [reflexivity| |];
      pose proof (Nat.le_max_l (treeDepth N a) (treeDepth N b));
      pose proof (Nat.le_max_r (treeDepth N a) (treeDepth N b)); lia.
  - rewrite IHD1,IHD2; [reflexivity| |];
      pose proof (Nat.le_max_l (treeDepth N a) (treeDepth N b));
      pose proof (Nat.le_max_r (treeDepth N a) (treeDepth N b)); lia.
  - rewrite H0; reflexivity.
Qed.
Theorem level_denotes_iff N names graph h a :
  LevelDenotes N names graph h a <-> exists fuel,denoteLevel N names graph fuel h=Some a.
Proof.
  split.
  - intros D; exists (treeDepth N a); apply denote_level_complete; [exact D|reflexivity].
  - intros [fuel H]; eapply denote_level_sound; exact H.
Qed.
Theorem level_denotes_unique N names graph h a b :
  LevelDenotes N names graph h a -> LevelDenotes N names graph h b -> a=b.
Proof.
  intros A B.
  pose proof (denote_level_complete N names graph h a A
    (Nat.max (treeDepth N a) (treeDepth N b)) (Nat.le_max_l _ _)) as E.
  pose proof (denote_level_complete N names graph h b B
    (Nat.max (treeDepth N a) (treeDepth N b)) (Nat.le_max_r _ _)) as F.
  congruence.
Qed.
Print Assumptions denote_level_sound.
Print Assumptions denote_level_complete.
Print Assumptions level_denotes_unique.
End AguaLArenaLevelDenotationProof.
