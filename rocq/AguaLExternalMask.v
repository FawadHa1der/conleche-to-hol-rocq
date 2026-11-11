(** Preserve selected external bytes through the existing physical compiler
    posts. This is a consequence of the proved write sets, not an additional
    simulation premise. The sequential driver uses its two saved words. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FullFrame X64MemoryOwnership X64Ownership
  AguaLPhysicalLayout AguaLProtectedMemory AguaLStatementPost.
Import X64Words X64 X64Frames X64FullFrame X64MemoryOwnership X64Ownership AguaLPhysicalLayout
  AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLExternalMask.
Record MemoryOn (P:word->Prop) (before after:memory) : Prop := {
  mask_owns : PreservesOwnership before after;
  mask_same : forall q,P q -> after q=before q
}.
Definition OutsideLayout G (P:word->Prop) :=
  forall q,P q -> ~WritableAddress G (stackHigh G) q.
Lemma memory_on_refl P m : MemoryOn P m m.
Proof. constructor; [apply ownership_refl|intros q H; reflexivity]. Qed.
Lemma memory_on_trans P a b c : MemoryOn P a b -> MemoryOn P b c -> MemoryOn P a c.
Proof.
  intros A B; constructor.
  - eapply ownership_trans; [exact (mask_owns A)|exact (mask_owns B)].
  - intros q Q; rewrite (@mask_same P b c B q Q); exact (@mask_same P a b A q Q).
Qed.
Lemma memory_on_equal P a b c : b=c -> MemoryOn P a b -> MemoryOn P a c.
Proof. intros -> H; exact H. Qed.
Theorem memory_on_pres G P top before after : OutsideLayout G P ->
  (top<=stackHigh G)%nat -> Pres G top before after -> MemoryOn P before after.
Proof.
  intros Outside Top Preserve; constructor; [exact (pres_grows Preserve)|].
  intros q Q; apply (pres_outside Preserve).
  intro Writable; apply (Outside q Q); eapply writable_mono; eassumption.
Qed.
Theorem memory_on_gpost G P top d u : OutsideLayout G P ->
  (top<=stackHigh G)%nat -> GPost G top d u -> MemoryOn P (dmem d) (dmem u).
Proof. intros Outside Top Post; eapply memory_on_pres; [exact Outside|exact Top|exact (gp_memory Post)]. Qed.
Theorem memory_on_tpost G P F d u : OutsideLayout G P ->
  (frameTop d F<=stackHigh G)%nat -> TPost G F d u -> MemoryOn P (dmem d) (dmem u).
Proof. intros Outside Top Post; eapply memory_on_pres; [exact Outside|exact Top|exact (tp_memory Post)]. Qed.
Theorem memory_on_full_frame P A B d u :
  (forall q,P q -> ~B q) -> FullFrame A B d u -> Keeps d u -> MemoryOn P (dmem d) (dmem u).
Proof. intros Outside Frame Keep; constructor; [exact Keep|intros q Q; apply (full_memory Frame),(Outside q Q)]. Qed.
Print Assumptions memory_on_tpost.
End AguaLExternalMask.
