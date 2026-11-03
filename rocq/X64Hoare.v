(** Compositional rules for concrete instruction blocks. Triple quantifies over
    every host layout and every continuation; it is defined from the actual
    all-runs instruction semantics. The rules below are proved, not assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64CompilerBin.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64CompilerBin.
Set Implicit Arguments.
Module X64Hoare.
Open Scope nat_scope.
Definition Triple (code : list directive) (P Q : data -> Prop) : Prop :=
  forall p (h : Host p) k d K,
    Segment p k code -> P d ->
    (forall t, Q t -> Eventually (hostExecutable h) K
      (State t (addrOf h (k + List.length code)))) ->
    Eventually (hostExecutable h) K (State d (addrOf h k)).

Lemma segment_app_left p k a b : Segment p k (a++b) -> Segment p k a.
Proof.
  intros H j d E; apply H. rewrite nth_error_app1; [exact E|].
  apply nth_error_Some; rewrite E; discriminate.
Qed.
Lemma segment_app_right p k a b : Segment p k (a++b) ->
  Segment p (k+List.length a) b.
Proof.
  intros H j d E. replace (k+List.length a+j) with (k+(List.length a+j)) by lia.
  apply H. rewrite nth_error_app2 by lia.
  replace (List.length a+j-List.length a) with j by lia; exact E.
Qed.
Theorem triple_nil P : Triple [] P P.
Proof. intros p h k d K C H A; specialize (A d H); now rewrite Nat.add_0_r in A. Qed.
Theorem triple_weaken code P P' Q Q' :
  (forall d, P' d -> P d) -> (forall d, Q d -> Q' d) ->
  Triple code P Q -> Triple code P' Q'.
Proof. intros HP HQ T p h k d K C H A; eapply T; eauto. Qed.
Theorem triple_app a b P Q R : Triple a P Q -> Triple b Q R -> Triple (a++b) P R.
Proof.
  intros A B p h k d K C H N.
  eapply A; [apply segment_app_left with (b:=b); exact C|exact H|].
  intros t HT. eapply B; [eapply segment_app_right; exact C|exact HT|].
  intros u HU. specialize (N u HU). rewrite app_length in N.
  replace (k+(List.length a+List.length b)) with (k+List.length a+List.length b) in N by lia.
  exact N.
Qed.
Theorem triple_exists code (I : Type) (P Q : I -> data -> Prop) :
  (forall i, Triple code (P i) (Q i)) ->
  Triple code (fun d=>exists i,P i d) (fun d=>exists i,Q i d).
Proof.
  intros T p h k d K C [i H] N. eapply T; [exact C|exact H|].
  intros t HT; apply N; exists i; exact HT.
Qed.
Theorem triple_movRI r z (Q : data -> Prop) :
  Triple [Instruction (Mov64 (Reg r) (Imm z))]
    (fun d=>Q (setReg d r (W z))) Q.
Proof.
  intros p h k d K C H N. eapply ev_movRI; [eapply segment_instruction; exact C|].
  replace (Datatypes.S k) with (k+1) by lia. apply N; exact H.
Qed.
Theorem triple_movRR dst src (Q : data -> Prop) :
  Triple [Instruction (Mov64 (Reg dst) (RM (Reg src)))]
    (fun d=>Q (setReg d dst (regs d src))) Q.
Proof.
  intros p h k d K C H N. eapply ev_movRR; [eapply segment_instruction; exact C|].
  replace (Datatypes.S k) with (k+1) by lia. apply N; exact H.
Qed.
Theorem triple_movRM dst a v (Q : data -> Prop) :
  Triple [Instruction (Mov64 (Reg dst) (RM (Mem a)))]
    (fun d=>load 8 (dmem d) (addr d a)=Some v /\ Q (setReg d dst (W v))) Q.
Proof.
  intros p h k d K C [H V] N. eapply ev_movRM; [eapply segment_instruction; exact C|exact H|].
  replace (Datatypes.S k) with (k+1) by lia. apply N; exact V.
Qed.
Theorem triple_movMR a src (Q : data -> Prop) :
  Triple [Instruction (Mov64 (Mem a) (RM (Reg src)))]
    (fun d=>(exists v,load 8 (dmem d) (addr d a)=Some v) /\
      Q (setMem d (store 8 (dmem d) (addr d a) (U (regs d src))))) Q.
Proof.
  intros p h k d K C [[v H] V] N. eapply ev_movMR; [eapply segment_instruction; exact C|exact H|].
  replace (Datatypes.S k) with (k+1) by lia. apply N; exact V.
Qed.
Theorem triple_binCode op (Q : data -> Prop) :
  Triple (binCode op)
    (fun d=>forall t, Result d t RAX (evalBin op (regs d RAX) (regs d RCX)) -> Q t) Q.
Proof.
  intros p h k d K C H N. eapply binCode_correct; [exact C|].
  intros t R; apply N,H; exact R.
Qed.
Print Assumptions triple_app.
End X64Hoare.
