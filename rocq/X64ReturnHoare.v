(** Continuation contracts for real RET to the word loaded from the stack.
    These contracts are derived from the instruction semantics, not an
    abstract function-return primitive. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Proofs X64Hoare X64RegFrame.
Import ListNotations X64Words X64 X64Parse X64Layout X64Proofs X64Hoare X64RegFrame.
Set Implicit Arguments.
Module X64ReturnHoare.
Definition ReturnTriple code target (P Q:data->Prop) := forall p (h:Host p) k d K,
  Segment p k code -> P d -> (forall t,Q t -> Eventually (hostExecutable h) K (State t target)) ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Theorem return_weaken code target P P' Q Q' :
  (forall d,P' d -> P d) -> (forall d,Q d -> Q' d) ->
  ReturnTriple code target P Q -> ReturnTriple code target P' Q'.
Proof. intros HP HQ T p h k d K C H N; eapply T; [exact C|apply HP,H|intros; apply N,HQ; assumption]. Qed.
Theorem return_prefix a b target P Q R : Triple a P Q -> ReturnTriple b target Q R ->
  ReturnTriple (a++b) target P R.
Proof.
  intros A B p h k d K C H N; eapply A; [eapply segment_app_left; exact C|exact H|].
  intros t T; eapply B; [eapply segment_app_right; exact C|exact T|exact N].
Qed.
Theorem return_prefix_bind a b target P Q R : Triple a P Q ->
  (forall d,Q d -> ReturnTriple b target (fun t=>t=d) R) -> ReturnTriple (a++b) target P R.
Proof.
  intros A B; eapply return_prefix; [exact A|]. intros p h k d K C H N; eapply B; [exact H|exact C|reflexivity|exact N].
Qed.
Theorem return_instruction d target : load 8 (dmem d) (regs d RSP)=Some (U target) ->
  ReturnTriple [Instruction Ret] target (fun t=>t=d)
    (fun t=>RegValue (oneReg RSP) d t RSP (add (regs d RSP) (W 8))).
Proof.
  intros Load p h k t K C Same N; subst t; eapply ev_ret;
    [eapply segment_instruction; exact C|exact Load|]. rewrite W_U; apply N,rv_reg.
Qed.
Print Assumptions return_instruction.
End X64ReturnHoare.
