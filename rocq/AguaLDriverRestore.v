(** The six actual ca_drv_done instructions before PUSH/RET. The saved
    original R15 and return address are loaded from real byte memory;
    all compiler result registers, including the restored RAX, survive. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Proofs X64Hoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLGenContract AguaLAbiStorePrefix AguaLTrampolineRestore.
Import ListNotations X64Words X64 X64Parse X64Layout X64Proofs X64Hoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLGenContract AguaLAbiStorePrefix AguaLTrampolineRestore.
Set Implicit Arguments.
Module AguaLDriverRestore.
Definition driverRestoreCode need :=
  [movRR RCX RAX;movRI RAX need;Instruction (Bin Add (Reg RAX) (RM (Reg R15)));
   movRM RSI (slot RAX 8);movRM R15 (slot RAX 0);movRR RAX RCX].
Definition driverCached d need := setReg (setReg d RCX (regs d RAX)) RAX need.
Definition driverSaveAddress d need := add (regs d R15) need.
Definition driverLocated d need :=
  setReg (setFlags (driverCached d need) (addFlags (regs d R15) need (driverSaveAddress d need)))
    RAX (driverSaveAddress d need).
Definition driverRestored d need target saved15 :=
  setReg (setReg (setReg (driverLocated d need) RSI target) R15 saved15) RAX (regs d RAX).
Lemma driver_move_register d r source :
  Triple [movRR r source] (fun u=>u=d) (fun u=>u=setReg d r (regs d source)).
Proof.
  intros prog h k u K Code Same Next; subst u.
  eapply ev_movRR; [eapply segment_instruction; exact Code|].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Lemma driver_add_register d r source :
  Triple [Instruction (Bin Add (Reg r) (RM (Reg source)))] (fun u=>u=d)
    (fun u=>u=setReg (setFlags d (addFlags (regs d source) (regs d r)
      (add (regs d source) (regs d r)))) r (add (regs d source) (regs d r))).
Proof.
  intros prog h k u K Code Same Next; subst u.
  eapply ev_instruction; [eapply segment_instruction; exact Code|].
  cbn [interp readOp]; rewrite !readReg64,writeReg64; cbn [All].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Theorem driver_restore_correct need d target saved15 :
  load 8 (dmem d) (addr (driverLocated d need) (slot RAX 8))=Some (U target) ->
  load 8 (dmem d) (addr (driverLocated d need) (slot RAX 0))=Some (U saved15) ->
  Triple (driverRestoreCode need) (fun u=>u=d)
    (fun u=>u=driverRestored d need target saved15).
Proof.
  intros Target Saved; unfold driverRestoreCode.
  change (Triple ([movRR RCX RAX]++[movRI RAX need;Instruction (Bin Add (Reg RAX) (RM (Reg R15)));
    movRM RSI (slot RAX 8);movRM R15 (slot RAX 0);movRR RAX RCX])
    (fun u=>u=d) (fun u=>u=driverRestored d need target saved15)).
  eapply triple_bind; [apply driver_move_register|].
  intros u ->; change (Triple ([movRI RAX need]++[Instruction (Bin Add (Reg RAX) (RM (Reg R15)));
    movRM RSI (slot RAX 8);movRM R15 (slot RAX 0);movRR RAX RCX])
    (fun u=>u=setReg d RCX (regs d RAX)) (fun u=>u=driverRestored d need target saved15)).
  eapply triple_bind; [apply immediate_exact|]; intros u ->.
  change (Triple ([Instruction (Bin Add (Reg RAX) (RM (Reg R15)))]++
    [movRM RSI (slot RAX 8);movRM R15 (slot RAX 0);movRR RAX RCX])
    (fun u=>u=driverCached d need) (fun u=>u=driverRestored d need target saved15)).
  eapply triple_bind; [apply driver_add_register|]; intros u ->.
  change (Triple ([movRM RSI (slot RAX 8)]++[movRM R15 (slot RAX 0);movRR RAX RCX])
    (fun u=>u=driverLocated d need) (fun u=>u=driverRestored d need target saved15)).
  eapply triple_bind; [apply move_memory_exact; exact Target|]; intros u ->.
  change (Triple ([movRM R15 (slot RAX 0)]++[movRR RAX RCX])
    (fun u=>u=setReg (driverLocated d need) RSI target) (fun u=>u=driverRestored d need target saved15)).
  eapply triple_bind; [apply move_memory_exact; exact Saved|]; intros u ->.
  apply driver_move_register.
Qed.
Theorem driver_restore_registers need d target saved15 :
  let u:=driverRestored d need target saved15 in
  dmem u=dmem d /\ regs u R15=saved15 /\ regs u RSI=target /\
  regs u RSP=regs d RSP /\ regs u RDX=regs d RDX /\
  (forall i,regs u (resReg i)=regs d (resReg i)).
Proof. repeat split; try reflexivity; intros [|[|[|[|[|i]]]]]; reflexivity. Qed.
Print Assumptions driver_restore_correct.
End AguaLDriverRestore.
