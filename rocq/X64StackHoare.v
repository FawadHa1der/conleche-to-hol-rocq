(** Concrete PUSH and register POP rules for the external trampoline.
    Stores are byte-memory stores and POP reads the actual stack word. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Proofs X64Hoare X64RegFrame X64FullFrame X64CallHoare AguaLOperands.
Import ListNotations X64Words X64 X64Parse X64Layout X64Proofs X64Hoare X64RegFrame X64FullFrame X64CallHoare AguaLOperands.
Set Implicit Arguments.
Module X64StackHoare.
Definition popState d r v := setReg (setReg d RSP (add (regs d RSP) (W 8))) r v.
Theorem push_instruction d o v : operandValue d o=Some v -> (exists old,load 8 (dmem d) (callSP d)=Some old) ->
  Triple [Instruction (Push o)] (fun t=>t=d) (fun t=>t=callState d v).
Proof.
  intros Value Owned p h k t K Code Same Next; subst t.
  eapply ev_instruction; [eapply segment_instruction; exact Code|]. cbn [interp].
  eapply readOp_value; [exact Value|]. apply writeMem_wp; split; [exact Owned|].
  cbn [All]; replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Theorem pop_instruction d r v : load 8 (dmem d) (regs d RSP)=Some (U v) ->
  Triple [Instruction (Pop (Reg r))] (fun t=>t=d) (fun t=>t=popState d r v).
Proof.
  intros Load p h k t K Code Same Next; subst t.
  eapply ev_instruction; [eapply segment_instruction; exact Code|]. cbn [interp].
  apply readMem_wp; exists (U v); split; [exact Load|]. rewrite W_U,writeReg64.
  cbn [All]; replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Lemma pop_effects d r v : RegFrame (regUnion (oneReg RSP) (oneReg r)) d (popState d r v).
Proof. unfold popState; eapply rf_trans; apply rf_reg. Qed.
Lemma pop_value d r v : regs (popState d r v) r=v.
Proof. unfold popState; cbn [regs setReg]; apply putReg_same. Qed.
Lemma pop_stack d r v : r<>RSP -> regs (popState d r v) RSP=add (regs d RSP) (W 8).
Proof. intro Other; unfold popState; cbn [regs setReg]; rewrite putReg_other by congruence; apply putReg_same. Qed.
Print Assumptions push_instruction.
Print Assumptions pop_instruction.
End X64StackHoare.
