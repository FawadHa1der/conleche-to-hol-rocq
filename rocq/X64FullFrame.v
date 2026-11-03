(** Shared frame for code mixing optimized register allocation with the
    stack-temporary fallback. Register and memory effects are tracked
    independently; flags are intentionally unconstrained. *)
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame.
Import X64Words X64 X64Frames X64RegFrame.
Set Implicit Arguments.
Module X64FullFrame.
Record FullFrame (allowedRegs : reg -> Prop) (allowedMem : word -> Prop) (before after : data) : Prop := {
  full_regs : forall r,~allowedRegs r -> regs after r=regs before r;
  full_memory : forall a,~allowedMem a -> dmem after a=dmem before a;
  full_zmms : zmms after=zmms before
}.
Lemma full_refl A B d : FullFrame A B d d.
Proof. constructor; auto. Qed.
Lemma full_weaken A B A' B' d t : (forall r,A r -> A' r) -> (forall a,B a -> B' a) ->
  FullFrame A B d t -> FullFrame A' B' d t.
Proof.
  intros RA MB [R M Z]; constructor; [intros r N; apply R; intro H; apply N,RA,H|
    intros a N; apply M; intro H; apply N,MB,H|exact Z].
Qed.
Lemma full_trans A B A' B' d t u : FullFrame A B d t -> FullFrame A' B' t u ->
  FullFrame (regUnion A A') (union B B') d u.
Proof.
  intros [R M Z] [R' M' Z']; constructor; [intros r N; rewrite R',R; unfold regUnion in N; tauto|
    intros a N; rewrite M',M; unfold union in N; tauto|congruence].
Qed.
Lemma full_trans_same A B d t u : FullFrame A B d t -> FullFrame A B t u -> FullFrame A B d u.
Proof. intros F G; eapply full_weaken with (A:=regUnion A A) (B:=union B B); [intros r H; unfold regUnion in H; tauto|intros a H; unfold union in H; tauto|eapply full_trans; eauto]. Qed.
Lemma full_from_register A B d t : RegFrame A d t -> FullFrame A B d t.
Proof. intros [R M Z]; constructor; [exact R|intros; now rewrite M|exact Z]. Qed.
Lemma full_from_memory A B d t : (forall r,scratch r -> A r) -> Frame B d t -> FullFrame A B d t.
Proof.
  intros S [R M Z]; constructor; [intros r N; apply R; intro H; apply N,S,H|exact M|exact Z].
Qed.
Definition registerPart d t := Data (regs t) (status t) (dmem d) (zmms t).
Lemma full_register_part A B d t : FullFrame A B d t -> RegFrame A d (registerPart d t).
Proof. intros [R M Z]; constructor; [exact R|reflexivity|exact Z]. Qed.
Lemma full_memory_part A B d t : FullFrame A B d t -> Frame B (registerPart d t) t.
Proof. intros [R M Z]; constructor; [reflexivity|exact M|reflexivity]. Qed.
Print Assumptions full_memory_part.
End X64FullFrame.
