(** A concrete ABI execution theorem for the committed checker.s entry point.
    A region smaller than the driver's actual required byte count takes
    ca_drv_decline and returns (RAX,RDX)=(0,1), without reading the input or
    touching the region. The only memory read is the caller's return address.
    The artifact module proves both instruction blocks occur in checker.s.
    This is one actual path, not the checker-acceptance capstone. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64Abi.
Definition driverNeed : Z := 6253472382992.
Definition startBlock : list directive := [
  Label "ca_start";
  Instruction (Mov64 (Reg RAX) (Imm driverNeed));
  Instruction (Cmp (Reg R9) (RM (Reg RAX)));
  Instruction (JumpIf CB "ca_drv_decline")].
Definition declineBlock : list directive := [
  Label "ca_drv_decline";
  Instruction (Mov64 (Reg RAX) (Imm 0));
  Instruction (Mov64 (Reg RDX) (Imm 1));
  Instruction Ret].
Definition compared (d : data) :=
  setFlags (setReg d RAX (W driverNeed))
    (subFlags (regs d R9) (W driverNeed) (sub (regs d R9) (W driverNeed))).
Definition declined (d : data) := setReg (setReg (compared d) RAX (W 0)) RDX (W 1).
Definition returned (d : data) := setReg (declined d) RSP (add (regs d RSP) (W 8)).
Definition DeclineResult (initial : data) (ra : Z) (s : state) : Prop :=
  pc s = W ra /\
  regs (machine s) RAX = W 0 /\ regs (machine s) RDX = W 1 /\
  regs (machine s) RSP = add (regs initial RSP) (W 8) /\
  dmem (machine s) = dmem initial /\ zmms (machine s) = zmms initial /\
  (forall r, r <> RAX -> r <> RDX -> r <> RSP -> regs (machine s) r = regs initial r).
Lemma returned_result d ra : DeclineResult d ra (State (returned d) (W ra)).
Proof.
  unfold DeclineResult,returned,declined,compared. cbn [pc machine regs dmem zmms setReg setFlags].
  repeat split; try reflexivity.
  intros r A D P. repeat rewrite putReg_other by assumption. reflexivity.
Qed.
Lemma compared_below d : U (regs d R9) < driverNeed -> test CB (status (compared d)) = true.
Proof.
  intro H. unfold compared; cbn [status setFlags]. rewrite cmp_unsigned_below.
  apply Z.ltb_lt. change (U (regs d R9) < 6253472382992). exact H.
Qed.

Theorem driver_declines_small_region program (h : Host program) d ra :
  Contains startBlock program -> Contains declineBlock program ->
  U (regs d R9) < driverNeed -> load 8 (dmem d) (regs d RSP) = Some ra ->
  Eventually (hostExecutable h) (DeclineResult d ra)
    (State d (labels (hostExecutable h) "ca_start")).
Proof.
  intros Hstart Hdecline Hsmall Hreturn.
  destruct (contains_segment Hstart) as [k C].
  destruct (contains_segment Hdecline) as [j D].
  unfold startBlock in C; unfold declineBlock in D.
  rewrite (segment_label h C).
  pose proof (segment_tail C) as C1.
  pose proof (segment_tail C1) as C2.
  pose proof (segment_tail C2) as C3.
  eapply ev_movRI; [eapply segment_instruction; exact C1|].
  eapply ev_cmpRR; [eapply segment_instruction; exact C2|].
  change (Eventually (hostExecutable h) (DeclineResult d ra)
    (State (compared d) (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S k)))))).
  eapply ev_branch; [eapply segment_instruction; exact C3|].
  cbn [machine]. rewrite compared_below by exact Hsmall.
  rewrite (segment_label h D).
  pose proof (segment_tail D) as D1.
  pose proof (segment_tail D1) as D2.
  pose proof (segment_tail D2) as D3.
  eapply ev_movRI; [eapply segment_instruction; exact D1|].
  eapply ev_movRI; [eapply segment_instruction; exact D2|].
  eapply ev_ret; [eapply segment_instruction; exact D3|exact Hreturn|].
  apply Ev_done. apply returned_result.
Qed.
Print Assumptions driver_declines_small_region.
End X64Abi.
