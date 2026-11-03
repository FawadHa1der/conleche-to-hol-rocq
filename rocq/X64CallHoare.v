(** Real CALL/RET composition at concrete byte-addressed host locations.
    The callee premise is an ordinary independently proved ReturnTriple;
    this rule does not assume compiler or checker refinement. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Proofs X64Memory X64Frames X64RegFrame X64FullFrame
  X64Hoare X64ReturnHoare AguaLStackFrames.
Import ListNotations X64Words X64 X64Parse X64Layout X64Proofs X64Memory X64Frames X64RegFrame X64FullFrame
  X64Hoare X64ReturnHoare AguaLStackFrames.
Set Implicit Arguments.
Module X64CallHoare.
Definition callSP d := sub (regs d RSP) (W 8).
Definition callState d next := setMem (setReg d RSP (callSP d)) (store 8 (dmem d) (callSP d) (U next)).
Lemma call_stack d next : regs (callState d next) RSP=callSP d.
Proof. unfold callState; cbn [regs setMem setReg]; apply putReg_same. Qed.
Lemma call_register d next r : r<>RSP -> regs (callState d next) r=regs d r.
Proof. intro R; unfold callState; cbn [regs setMem setReg]; apply putReg_other,R. Qed.
Lemma call_return_word d next : load 8 (dmem (callState d next)) (regs (callState d next) RSP)=Some (U next).
Proof. rewrite call_stack; cbn [callState dmem setMem]; apply load_store_word. Qed.
Lemma call_effects d next : FullFrame (oneReg RSP) (region (callSP d) 8) d (callState d next).
Proof.
  constructor.
  - intros r R; apply call_register; exact R.
  - intros q Q; cbn [callState dmem setMem]; apply store_word_frame; intros j J E; apply Q; exists j; split; assumption.
  - reflexivity.
Qed.
Lemma call_return_stack d : add (callSP d) (W 8)=regs d RSP.
Proof. apply sub_add_restore. Qed.
Theorem call_return_rule p (h:Host p) callIndex entryIndex name body d Q K :
  Segment p callIndex [Instruction (Call name)] -> Segment p entryIndex body ->
  labels (hostExecutable h) name=addrOf h entryIndex ->
  (exists old,load 8 (dmem d) (callSP d)=Some old) ->
  ReturnTriple body (addrOf h (Datatypes.S callIndex))
    (fun t=>t=callState d (addrOf h (Datatypes.S callIndex))) Q ->
  (forall t,Q t -> Eventually (hostExecutable h) K (State t (addrOf h (Datatypes.S callIndex)))) ->
  Eventually (hostExecutable h) K (State d (addrOf h callIndex)).
Proof.
  intros Site Body Entry [old Owned] Callee Continue; eapply ev_call;
    [eapply segment_instruction; exact Site|exact Owned|].
  change (Eventually (hostExecutable h) K (State (callState d (addrOf h (Datatypes.S callIndex))) (labels (hostExecutable h) name))).
  rewrite Entry; eapply Callee; [exact Body|reflexivity|exact Continue].
Qed.
Theorem call_empty_return p (h:Host p) callIndex entryIndex name d K :
  Segment p callIndex [Instruction (Call name)] -> Segment p entryIndex [Instruction Ret] ->
  labels (hostExecutable h) name=addrOf h entryIndex ->
  (exists old,load 8 (dmem d) (callSP d)=Some old) ->
  (forall t,FullFrame (oneReg RSP) (region (callSP d) 8) d t -> regs t RSP=regs d RSP ->
    Eventually (hostExecutable h) K (State t (addrOf h (Datatypes.S callIndex)))) ->
  Eventually (hostExecutable h) K (State d (addrOf h callIndex)).
Proof.
  intros Site Body Entry Owned Next; eapply call_return_rule; [exact Site|exact Body|exact Entry|exact Owned| |].
  - apply return_instruction,call_return_word.
  - intros t V; apply Next.
    + eapply full_trans_same; [apply call_effects|apply full_from_register; exact (rv_frame V)].
    + rewrite (rv_value V),call_stack,call_return_stack; reflexivity.
Qed.
Print Assumptions call_return_rule.
Print Assumptions call_empty_return.
End X64CallHoare.
