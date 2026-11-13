(** Finite name readback is sound, complete and unique, including the exact
    unsigned-word to natural-number conversion of numeric components. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaNameGraph AguaLArenaNameDenotation.
Import X64Words AguaLArenaNameGraph AguaLArenaNameDenotation.
Unset Implicit Arguments.
Module AguaLArenaNameDenotationProof.
Fixpoint nameDepth (n:nameTree) : nat := match n with
| NameAnon=>1 | NameStr p _ | NameNum p _=>Datatypes.S (nameDepth p) end.
Theorem denote_name_sound graph fuel h n : denoteName graph fuel h=Some n -> NameDenotes graph h n.
Proof.
  revert h n; induction fuel as [|fuel IH]; intros h n H; [discriminate|].
  cbn [denoteName] in H; destruct (nameView graph h) as [node|] eqn:V; [|discriminate].
  destruct node as [|p s|p k].
  - inversion H; subst; apply denotes_anon; exact V.
  - destruct (denoteName graph fuel p) as [parent|] eqn:E; [|discriminate].
    inversion H; subst; eapply denotes_str; [exact V|now apply IH].
  - destruct (denoteName graph fuel p) as [parent|] eqn:E; [|discriminate].
    inversion H; subst; eapply denotes_num; [exact V|now apply IH].
Qed.
Theorem denote_name_complete graph h n : NameDenotes graph h n ->
  forall fuel,(nameDepth n<=fuel)%nat -> denoteName graph fuel h=Some n.
Proof.
  intros D; induction D; intros fuel Bound; destruct fuel as [|fuel];
    cbn [nameDepth] in Bound; try lia; cbn [denoteName]; rewrite H.
  - reflexivity.
  - rewrite IHD by lia; reflexivity.
  - rewrite IHD by lia; reflexivity.
Qed.
Theorem name_denotes_iff graph h n : NameDenotes graph h n <-> exists fuel,denoteName graph fuel h=Some n.
Proof.
  split.
  - intro D; exists (nameDepth n); apply denote_name_complete; [exact D|reflexivity].
  - intros [fuel H]; eapply denote_name_sound; exact H.
Qed.
Theorem name_denotes_unique graph h a b : NameDenotes graph h a -> NameDenotes graph h b -> a=b.
Proof.
  intros A B.
  pose proof (denote_name_complete graph h a A (Nat.max (nameDepth a) (nameDepth b)) (Nat.le_max_l _ _)) as E.
  pose proof (denote_name_complete graph h b B (Nat.max (nameDepth a) (nameDepth b)) (Nat.le_max_r _ _)) as F.
  congruence.
Qed.
Theorem denote_name_mono graph fuel later h n : (fuel<=later)%nat ->
  denoteName graph fuel h=Some n -> denoteName graph later h=Some n.
Proof.
  revert later h n; induction fuel as [|fuel IH]; intros later h n Le H; [discriminate|].
  destruct later as [|later]; [lia|].
  cbn [denoteName] in H |- *; destruct (nameView graph h) as [node|]; [|discriminate].
  destruct node as [|p s|p k]; [exact H| |];
    destruct (denoteName graph fuel p) as [parent|] eqn:E; [|discriminate| |discriminate];
    rewrite (IH later p parent ltac:(lia) E); exact H.
Qed.
Print Assumptions denote_name_sound.
Print Assumptions denote_name_complete.
Print Assumptions name_denotes_unique.
Print Assumptions denote_name_mono.
End AguaLArenaNameDenotationProof.
