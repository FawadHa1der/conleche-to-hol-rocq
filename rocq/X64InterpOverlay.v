(** Simulation of the complete instruction language. The logical
    machine cannot satisfy All via an external load or store. Undefined
    flags are coupled by quantifying over the same arbitrary bit on
    both sides, without choosing a convenient flag value. *)
From Stdlib Require Import Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CodeOverlay.
Import X64Words X64 X64CodeOverlay.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InterpOverlay.
Section Effects.
Context {A B' : Type} (image : memory) (P : A -> Prop) (Q : B' -> Prop).

Lemma read_memory n s t a (k : word -> data -> effect A) (l : word -> data -> effect B') :
  DataOverlay image s t ->
  (forall v, All P (k v s) -> All Q (l v t)) ->
  All P (readMem n s a k) -> All Q (readMem n t a l).
Proof.
  intros [_ [_ [_ Frame]]] Next. unfold readMem. cbn [All].
  destruct (load n (dmem s) a) as [v|] eqn:Read; [|contradiction].
  rewrite (overlay_load _ _ _ _ _ _ Frame Read). apply Next.
Qed.

Lemma read_rm n s t r (k : word -> data -> effect A) (l : word -> data -> effect B') :
  DataOverlay image s t ->
  (forall v, All P (k v s) -> All Q (l v t)) ->
  All P (readRM n s r k) -> All Q (readRM n t r l).
Proof.
  intros Related Next. destruct r as [r|a]; cbn [readRM].
  - rewrite (proj1 Related). apply Next.
  - rewrite (overlay_address _ _ _ a Related). apply read_memory; assumption.
Qed.

Lemma read_operand s t src (k : word -> data -> effect A) (l : word -> data -> effect B') :
  DataOverlay image s t ->
  (forall v, All P (k v s) -> All Q (l v t)) ->
  All P (readOp s src k) -> All Q (readOp t src l).
Proof.
  intros Related Next. destruct src; cbn [readOp].
  - apply read_rm; assumption.
  - apply Next.
Qed.

Lemma write_memory n s t a v (k : data -> effect A) (l : data -> effect B') :
  DataOverlay image s t ->
  (forall x y, DataOverlay image x y -> All P (k x) -> All Q (l y)) ->
  All P (writeMem n s a v k) -> All Q (writeMem n t a v l).
Proof.
  intros [R [F [V Frame]]] Next. unfold writeMem. cbn [All].
  destruct (load n (dmem s) a) as [old|] eqn:Read; [|contradiction].
  rewrite (overlay_load _ _ _ _ _ _ Frame Read). apply Next.
  split; [exact R|]. split; [exact F|]. split; [exact V|].
  exact (overlay_store image n _ _ a old (U v) Frame Read).
Qed.

Lemma write_rm n s t dst v (k : data -> effect A) (l : data -> effect B') :
  DataOverlay image s t ->
  (forall x y, DataOverlay image x y -> All P (k x) -> All Q (l y)) ->
  All P (writeRM n s dst v k) -> All Q (writeRM n t dst v l).
Proof.
  intros Related Next. destruct dst as [r|a]; cbn [writeRM].
  - apply Next. now apply overlay_reg.
  - rewrite (overlay_address _ _ _ a Related). apply write_memory; assumption.
Qed.

Lemma undefined_bit (k : bool -> effect A) (l : bool -> effect B') :
  (forall b, All P (k b) -> All Q (l b)) ->
  All P (Undefined k) -> All Q (Undefined l).
Proof. intros Both Before b. exact (Both b (Before b)). Qed.

Lemma product_flags s t overflow (k : data -> effect A) (l : data -> effect B') :
  DataOverlay image s t ->
  (forall x y, DataOverlay image x y -> All P (k x) -> All Q (l y)) ->
  All P (undefinedProduct s overflow k) -> All Q (undefinedProduct t overflow l).
Proof.
  intros Frame Next. unfold undefinedProduct.
  do 4 (apply undefined_bit; intro). apply Next. now apply overlay_flags.
Qed.

Theorem interp_overlay labels npc i s t
    (k : data -> effect A) (l : data -> effect B')
    (j : word -> data -> effect A) (h : word -> data -> effect B') :
  DataOverlay image s t ->
  (forall x y, DataOverlay image x y -> All P (k x) -> All Q (l y)) ->
  (forall p x y, DataOverlay image x y -> All P (j p x) -> All Q (h p y)) ->
  All P (interp labels npc i s k j) -> All Q (interp labels npc i t l h).
Proof.
  intros Frame Next Jump.
  pose proof (proj1 Frame) as Regs. pose proof (proj1 (proj2 Frame)) as Flags.
  destruct i as [dst src|dst src|dst src|dst src|op dst src|left right|
    dst src|src|sh dst count|cc dst src|src|dst|target|cc target|target| |dst src];
    cbn [interp].
  - apply read_operand; [exact Frame|]. intro v. apply write_rm; assumption.
  - apply read_rm; [exact Frame|]. intro v. apply write_rm; assumption.
  - rewrite (overlay_address _ _ _ src Frame). apply read_memory; [exact Frame|].
    intro v. apply Next. now apply overlay_reg.
  - rewrite (overlay_address _ _ _ src Frame). apply Next. now apply overlay_reg.
  - destruct op.
    + apply read_operand; [exact Frame|]. intro a. apply read_rm; [exact Frame|].
      intro b. apply write_rm; [now apply overlay_flags|exact Next].
    + apply read_operand; [exact Frame|]. intro a. apply read_rm; [exact Frame|].
      intro b. apply write_rm; [now apply overlay_flags|exact Next].
    + apply read_rm; [exact Frame|]. intro a. apply read_operand; [exact Frame|].
      intro b. apply undefined_bit. intro af. apply write_rm; [now apply overlay_flags|exact Next].
    + apply read_rm; [exact Frame|]. intro a. apply read_operand; [exact Frame|].
      intro b. apply undefined_bit. intro af. apply write_rm; [now apply overlay_flags|exact Next].
    + apply read_rm; [exact Frame|]. intro a. apply read_operand; [exact Frame|].
      intro b. apply undefined_bit. intro af. apply write_rm; [now apply overlay_flags|exact Next].
  - apply read_rm; [exact Frame|]. intro a. apply read_operand; [exact Frame|].
    intro b. apply Next. now apply overlay_flags.
  - apply read_rm; [exact Frame|]. intro a. apply read_operand; [exact Frame|].
    intro b. apply product_flags; [now apply overlay_reg|exact Next].
  - rewrite Regs. apply read_rm; [exact Frame|]. intro b.
    apply product_flags; [now apply overlay_reg, overlay_reg|exact Next].
  - apply read_rm; [exact Frame|]. intro a. rewrite (overlay_shift_count _ _ _ count Frame).
    destruct (Z.eqb (shiftCount t count) 0); [apply write_rm; assumption|].
    apply undefined_bit. intro af. destruct (Z.eqb (shiftCount t count) 1).
    + apply write_rm; [now apply overlay_flags|exact Next].
    + apply undefined_bit. intro ofl. apply write_rm; [now apply overlay_flags|exact Next].
  - apply read_rm; [exact Frame|]. intro v. rewrite Flags, Regs.
    apply Next. now apply overlay_reg.
  - apply read_operand; [exact Frame|]. intro v. rewrite Regs.
    apply write_memory; [exact Frame|]. intros x y D. apply Next. now apply overlay_reg.
  - rewrite Regs. apply read_memory; [exact Frame|]. intro v.
    apply write_rm; [now apply overlay_reg|exact Next].
  - now apply Jump.
  - rewrite Flags. destruct (test cc (status t)); [now apply Jump|now apply Next].
  - rewrite Regs. apply write_memory; [now apply overlay_reg|apply Jump].
  - rewrite Regs. apply read_memory; [exact Frame|]. intro v.
    apply Jump. now apply overlay_reg.
  - apply read_rm; [exact Frame|]. intro v. rewrite (overlay_address _ _ _ dst Frame).
    apply write_memory; assumption.
Qed.
End Effects.
End X64InterpOverlay.
Print Assumptions X64InterpOverlay.interp_overlay.
