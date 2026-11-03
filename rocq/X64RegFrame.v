(** Register-set frames for the optimized register-stack generator. Unlike
    compileE's three-scratch-register frame, this tracks the exact chosen
    destination and temporary registers. Memory is preserved point for point. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words X64 X64Frames.
Import X64Words X64 X64Frames.
Set Implicit Arguments.
Module X64RegFrame.
Definition oneReg (r q : reg) := q=r.
Definition regUnion (A B : reg -> Prop) q := A q \/ B q.
Record RegFrame (allowed : reg -> Prop) (before after : data) : Prop := {
  rf_regs : forall r,~allowed r -> regs after r=regs before r;
  rf_memory : dmem after=dmem before;
  rf_zmms : zmms after=zmms before
}.
Record RegValue allowed before after dst value : Prop := {
  rv_frame : RegFrame allowed before after;
  rv_value : regs after dst=value
}.
Lemma rf_refl A d : RegFrame A d d.
Proof. constructor; auto. Qed.
Lemma rf_weaken A B d t : (forall q,A q -> B q) -> RegFrame A d t -> RegFrame B d t.
Proof. intros AB [R M Z]; constructor; auto; intros q Q; apply R; intro H; apply Q,AB,H. Qed.
Lemma rf_trans A B d t u : RegFrame A d t -> RegFrame B t u -> RegFrame (regUnion A B) d u.
Proof.
  intros [R M Z] [R' M' Z']; constructor; [|congruence|congruence].
  unfold regUnion; intros q Q; rewrite R',R; tauto.
Qed.
Lemma rf_flags A d f : RegFrame A d (setFlags d f).
Proof. constructor; reflexivity. Qed.
Lemma rf_reg d r v : RegFrame (oneReg r) d (setReg d r v).
Proof. constructor; try reflexivity; intros q Q; apply putReg_other,Q. Qed.
Lemma rv_reg d r v : RegValue (oneReg r) d (setReg d r v) r v.
Proof. constructor; [apply rf_reg|apply putReg_same]. Qed.
Lemma rv_reg_flags d f r v : RegValue (oneReg r) d (setReg (setFlags d f) r v) r v.
Proof. constructor; [constructor|]; cbn [regs dmem zmms setReg setFlags]; try reflexivity; [intros; apply putReg_other; assumption|apply putReg_same]. Qed.
Lemma rv_flags_reg d f r v : RegValue (oneReg r) d (setFlags (setReg d r v) f) r v.
Proof. apply rv_reg_flags. Qed.
Lemma rv_weaken A B d t r v : (forall q,A q -> B q) -> RegValue A d t r v -> RegValue B d t r v.
Proof. intros AB [F V]; constructor; [eapply rf_weaken; eauto|exact V]. Qed.
Theorem rf_scratch A d t F : (forall q,A q -> scratch q) -> RegFrame A d t -> Frame F d t.
Proof.
  intros AS [R M Z]; constructor.
  - intros q Q; apply R; intro H; apply Q,AS,H.
  - intros; now rewrite M.
  - exact Z.
Qed.
Print Assumptions rf_scratch.
End X64RegFrame.
