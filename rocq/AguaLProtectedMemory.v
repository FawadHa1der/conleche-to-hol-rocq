(** Upstream Pres: every owned byte stays owned, and bytes outside the
    writable stack prefix, arrays, result area and globals remain unchanged.
    The frame rule below derives it from actual instruction frames. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64FullFrame X64MemoryOwnership X64Ownership AguaLPhysicalLayout.
Import X64Words X64 X64Memory X64Frames X64FullFrame X64MemoryOwnership X64Ownership AguaLPhysicalLayout.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLProtectedMemory.
Definition Writable G top x := (stackLow G<=x /\ x<top) \/ InArrays G x \/ InResult G x \/ InGlobal G x.
Definition WritableAddress G top q := Writable G top (Z.to_nat (U q)).
Record Pres G top m m' : Prop := {
  pres_grows : PreservesOwnership m m';
  pres_same : forall x,(Z.of_nat x<wordModulus)%Z ->
    ~(stackLow G<=x /\ x<top) -> ~InArrays G x -> ~InResult G x -> ~InGlobal G x ->
    m' (address x)=m (address x)
}.
Lemma pres_refl G top m : Pres G top m m.
Proof. constructor; [apply ownership_refl|reflexivity]. Qed.
Lemma pres_trans G top m m' m'' : Pres G top m m' -> Pres G top m' m'' -> Pres G top m m''.
Proof.
  intros P Q; constructor; [eapply ownership_trans; [exact (pres_grows P)|exact (pres_grows Q)]|].
  intros x B S A R V; rewrite (pres_same Q B S A R V),(pres_same P B S A R V); reflexivity.
Qed.
Lemma pres_mono G top top' m m' : Pres G top m m' -> top<=top' -> Pres G top' m m'.
Proof.
  intros P Bound; constructor; [exact (pres_grows P)|].
  intros x B S A R V; apply (pres_same P B); [unfold not in *; intros [Lo Hi]; apply S; lia|exact A|exact R|exact V].
Qed.
Lemma address_coordinate q : address (Z.to_nat (U q))=q.
Proof. unfold address; rewrite Z2Nat.id by (pose proof (U_range q); lia); apply W_U. Qed.
Lemma bounded_coordinate x : (Z.of_nat x<wordModulus)%Z -> Z.to_nat (U (address x))=x.
Proof. intro B; rewrite address_value by exact B; apply Nat2Z.id. Qed.
Lemma pres_outside G top m m' q : Pres G top m m' -> ~WritableAddress G top q -> m' q=m q.
Proof.
  intros P N; unfold WritableAddress,Writable in N; rewrite <-(address_coordinate q).
  apply (pres_same P); [rewrite Z2Nat.id by (pose proof (U_range q); lia); apply U_range|tauto|tauto|tauto|tauto].
Qed.
Lemma pres_of_frame G top A B d u : Keeps d u -> FullFrame A B d u ->
  (forall q,B q -> WritableAddress G top q) -> Pres G top (dmem d) (dmem u).
Proof.
  intros K F Region; constructor; [exact K|]. intros x Bound S Arr Res Glob; apply (full_memory F).
  intro H; specialize (Region _ H); unfold WritableAddress in Region; rewrite bounded_coordinate in Region by exact Bound.
  unfold Writable in Region; tauto.
Qed.
Lemma pres_of_memory_frame G top B d u : Keeps d u -> Frame B d u ->
  (forall q,B q -> WritableAddress G top q) -> Pres G top (dmem d) (dmem u).
Proof. intros K F B0; eapply pres_of_frame; [exact K|apply full_from_memory with (A:=scratch); [auto|exact F]|exact B0]. Qed.
Lemma pres_unchanged G top m m' : m'=m -> Pres G top m m'.
Proof. intro E; subst; apply pres_refl. Qed.
Lemma writable_mono G top top' q : top<=top' -> WritableAddress G top q -> WritableAddress G top' q.
Proof. unfold WritableAddress,Writable; intros Le [[Lo Hi]|H]; [left; lia|right; exact H]. Qed.
Print Assumptions pres_of_frame.
Print Assumptions pres_outside.
End AguaLProtectedMemory.
