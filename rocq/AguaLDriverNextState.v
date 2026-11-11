(** The exact four instructions selecting phase B after the successful
    phase-A marker test, and the following concrete CALL memory effect. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64Memory X64MemoryOwnership X64CallHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix AguaLDriverRestore AguaLStackFrames
  AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64Memory X64MemoryOwnership X64CallHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix AguaLDriverRestore AguaLStackFrames
  AguaLPhysicalLayout AguaLPhysicalMemory.
Unset Implicit Arguments.
Module AguaLDriverNextState.
Definition driverNextCode := [Instruction (Bin Sub (Reg RAX) (RM (Reg RCX)));
  movRR RDX RAX;movRI RSI (W 0);movRR R8 R15].
Definition driverSubtracted d := setReg
  (setFlags d (subFlags (regs d RAX) (regs d RCX) (sub (regs d RAX) (regs d RCX))))
  RAX (sub (regs d RAX) (regs d RCX)).
Definition driverNextState d := setReg (setReg (setReg (driverSubtracted d)
  RDX (sub (regs d RAX) (regs d RCX))) RSI (W 0)) R8 (regs d R15).
Definition driverSecondState d target := callState (driverNextState d) target.
Lemma driver_subtract_register d : Triple [Instruction (Bin Sub (Reg RAX) (RM (Reg RCX)))]
  (fun u=>u=d) (fun u=>u=driverSubtracted d).
Proof.
  intros p h k u K Code Same Next; subst u.
  eapply ev_instruction; [eapply segment_instruction; exact Code|].
  cbn [interp readOp]; rewrite !readReg64,writeReg64; cbn [All].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Theorem driver_next_correct d : Triple driverNextCode (fun u=>u=d) (fun u=>u=driverNextState d).
Proof.
  unfold driverNextCode; change (Triple ([Instruction (Bin Sub (Reg RAX) (RM (Reg RCX)))]++
    [movRR RDX RAX;movRI RSI (W 0);movRR R8 R15]) (fun u=>u=d) (fun u=>u=driverNextState d)).
  eapply triple_bind; [apply driver_subtract_register|]; intros u ->.
  change (Triple ([movRR RDX RAX]++[movRI RSI (W 0);movRR R8 R15])
    (fun u=>u=driverSubtracted d) (fun u=>u=driverNextState d)).
  eapply triple_bind; [apply driver_move_register|]; intros u ->.
  change (Triple ([movRI RSI (W 0)]++[movRR R8 R15])
    (fun u=>u=setReg (driverSubtracted d) RDX (sub (regs d RAX) (regs d RCX))) (fun u=>u=driverNextState d)).
  eapply triple_bind; [apply immediate_exact|]; intros u ->; apply driver_move_register.
Qed.
Lemma driver_next_memory d : dmem (driverNextState d)=dmem d.
Proof. reflexivity. Qed.
Lemma driver_next_base d : regs (driverNextState d) R8=regs d R15.
Proof. reflexivity. Qed.
Lemma driver_next_range d : regs (driverNextState d) RSI=W 0 /\
  regs (driverNextState d) RDX=sub (regs d RAX) (regs d RCX).
Proof. split; reflexivity. Qed.
Lemma driver_next_register d r : r<>RAX -> r<>RDX -> r<>RSI -> r<>R8 ->
  regs (driverNextState d) r=regs d r.
Proof. intros AX DX SI V8; destruct r; try contradiction; reflexivity. Qed.
Lemma driver_second_call_address d sp : regs d RSP=address (sp+8) -> callSP (driverNextState d)=address sp.
Proof.
  intro Stack; unfold callSP; rewrite driver_next_register by discriminate; rewrite Stack.
  rewrite <-address_offset; unfold offset; change (sub (add (address sp) (W 8)) (W 8)=address sp).
  apply add_sub_restore.
Qed.
Lemma driver_second_memory d sp target : regs d RSP=address (sp+8) ->
  dmem (driverSecondState d target)=store 8 (dmem d) (address sp) (U target).
Proof.
  intro Stack; unfold driverSecondState,callState; cbn [dmem setMem].
  rewrite (driver_second_call_address d sp Stack); rewrite driver_next_memory; reflexivity.
Qed.
Lemma driver_second_register d target r : r<>RSP ->
  regs (driverSecondState d target) r=regs (driverNextState d) r.
Proof. apply call_register. Qed.
Lemma driver_second_stack d sp target : regs d RSP=address (sp+8) ->
  regs (driverSecondState d target) RSP=address sp.
Proof. intro Stack; unfold driverSecondState; rewrite call_stack; apply driver_second_call_address,Stack. Qed.
Lemma driver_second_return d sp target : regs d RSP=address (sp+8) ->
  load 8 (dmem (driverSecondState d target)) (address sp)=Some (U target).
Proof. intro Stack; rewrite (driver_second_memory d sp target Stack); apply load_store_word. Qed.
Print Assumptions driver_next_correct.
End AguaLDriverNextState.
