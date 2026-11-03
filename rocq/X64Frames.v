(** Register and byte-memory frames for composing the real compiler. Scratch
    memory is a set of addresses, so overlap and address wrap are explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CompilerBin.
Import X64Words X64 X64Memory X64MemoryFrames X64CompilerBin.
Set Implicit Arguments.
Module X64Frames.
Definition scratch r := r=RAX \/ r=RCX \/ r=RDX.
Definition region (a : word) (n : nat) q := exists i,(i<n)%nat /\ q=offset a i.
Definition union (A B : word -> Prop) q := A q \/ B q.
Record Frame (allowed : word -> Prop) (before after : data) : Prop := {
  frame_regs : forall r, ~scratch r -> regs after r=regs before r;
  frame_memory : forall q, ~allowed q -> dmem after q=dmem before q;
  frame_zmms : zmms after=zmms before
}.
Record ValueFrame allowed before after v : Prop := {
  value_frame : Frame allowed before after;
  value_rax : regs after RAX=v
}.
Lemma frame_refl allowed d : Frame allowed d d.
Proof. constructor; auto. Qed.
Lemma frame_weaken A B d t : (forall q,A q -> B q) -> Frame A d t -> Frame B d t.
Proof. intros H [R M Z]; constructor; [exact R| |exact Z]. intros q N; apply M; firstorder. Qed.
Lemma frame_trans A B d t u : Frame A d t -> Frame B t u -> Frame (union A B) d u.
Proof.
  intros [R M Z] [R' M' Z']; constructor.
  - intros r H; now rewrite R',R by assumption.
  - intros q H; unfold union in H. rewrite M',M; tauto.
  - congruence.
Qed.
Lemma frame_setReg allowed d r v : scratch r -> Frame allowed d (setReg d r v).
Proof.
  intro H; constructor; cbn [regs dmem zmms setReg]; auto.
  intros t N. apply putReg_other. intro E; subst; contradiction.
Qed.
Lemma frame_setFlags allowed d f : Frame allowed d (setFlags d f).
Proof. constructor; reflexivity. Qed.
Lemma frame_store n d a v : Frame (region a n) d (setMem d (store n (dmem d) a v)).
Proof.
  constructor; cbn [regs dmem zmms setMem]; try reflexivity.
  intros q N; apply store_outside. intros i I E; apply N; exists i; auto.
Qed.
Lemma frame_load A d t a n : Frame A d t ->
  (forall i,(i<n)%nat -> ~A (offset a i)) -> load n (dmem t) a=load n (dmem d) a.
Proof. intros F D; apply load_ext; intros i I; apply (frame_memory F),D,I. Qed.
Lemma frame_rsp A d t : Frame A d t -> regs t RSP=regs d RSP.
Proof. intro H; apply (frame_regs H); unfold scratch; intuition discriminate. Qed.
Lemma frame_r15 A d t : Frame A d t -> regs t R15=regs d R15.
Proof. intro H; apply (frame_regs H); unfold scratch; intuition discriminate. Qed.
Lemma frame_binResult allowed d t v : Result d t RAX v -> ValueFrame allowed d t v.
Proof.
  intros [V R M Z]. constructor; [|exact V]. constructor; auto.
  - intros r N; apply R; unfold scratch in N; intuition.
  - intros q H; now rewrite M.
Qed.
Lemma value_weaken A B d t v : (forall q,A q -> B q) -> ValueFrame A d t v -> ValueFrame B d t v.
Proof. intros H [F V]; constructor; [eapply frame_weaken; eauto|exact V]. Qed.
Print Assumptions frame_load.
End X64Frames.
