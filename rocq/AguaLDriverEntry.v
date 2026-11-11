(** Actual driver setup after the size guard: save R15, pop and save the
    external destination, retain the region pointer in R15, and supply the
    smaller compiler allocation size. This is a concrete instruction block. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64StoreValues X64StackHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix AguaLDriverRestore.
Import ListNotations X64Words X64 X64Parse X64Hoare X64StoreValues X64StackHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix AguaLDriverRestore.
Set Implicit Arguments.
Module AguaLDriverEntry.
Definition driverEntryCode need :=
  [movRI RAX need;Instruction (Bin Add (Reg RAX) (RM (Reg R8)));
   movMR (slot RAX 0) R15;Instruction (Pop (Reg R11));movMR (slot RAX 8) R11;
   movRR R15 R8;movRI R9 need].
Definition driverInitialPointer d need :=
  setReg (setFlags (setReg d RAX need) (addFlags (regs d R8) need (add (regs d R8) need)))
    RAX (add (regs d R8) need).
Definition driverInitialSaved d need :=
  storedValue 8 (driverInitialPointer d need) (slot RAX 0) (regs d R15).
Definition driverInitialPopped d need target := popState (driverInitialSaved d need) R11 target.
Definition driverInitialWords d need target :=
  storedValue 8 (driverInitialPopped d need target) (slot RAX 8) target.
Definition driverEntryReady d need target :=
  setReg (setReg (driverInitialWords d need target) R15 (regs d R8)) R9 need.
Theorem driver_entry_correct d need target :
  (exists old,load 8 (dmem d) (addr (driverInitialPointer d need) (slot RAX 0))=Some old) ->
  load 8 (dmem (driverInitialSaved d need)) (regs d RSP)=Some (U target) ->
  (exists old,load 8 (dmem (driverInitialPopped d need target))
    (addr (driverInitialPopped d need target) (slot RAX 8))=Some old) ->
  Triple (driverEntryCode need) (fun u=>u=d) (fun u=>u=driverEntryReady d need target).
Proof.
  intros First Target Second; unfold driverEntryCode.
  change (Triple ([movRI RAX need]++[Instruction (Bin Add (Reg RAX) (RM (Reg R8)));
    movMR (slot RAX 0) R15;Instruction (Pop (Reg R11));movMR (slot RAX 8) R11;movRR R15 R8;movRI R9 need])
    (fun u=>u=d) (fun u=>u=driverEntryReady d need target)).
  eapply triple_bind; [apply immediate_exact|]; intros u ->.
  change (Triple ([Instruction (Bin Add (Reg RAX) (RM (Reg R8)))]++
    [movMR (slot RAX 0) R15;Instruction (Pop (Reg R11));movMR (slot RAX 8) R11;movRR R15 R8;movRI R9 need])
    (fun u=>u=setReg d RAX need) (fun u=>u=driverEntryReady d need target)).
  eapply triple_bind; [apply driver_add_register|]; intros u ->.
  change (Triple ([movMR (slot RAX 0) R15]++
    [Instruction (Pop (Reg R11));movMR (slot RAX 8) R11;movRR R15 R8;movRI R9 need])
    (fun u=>u=driverInitialPointer d need) (fun u=>u=driverEntryReady d need target)).
  eapply triple_bind; [apply word_store_exact; [reflexivity|exact First]|]; intros u ->.
  change (Triple ([Instruction (Pop (Reg R11))]++[movMR (slot RAX 8) R11;movRR R15 R8;movRI R9 need])
    (fun u=>u=driverInitialSaved d need) (fun u=>u=driverEntryReady d need target)).
  eapply triple_bind; [apply pop_instruction; exact Target|]; intros u ->.
  change (Triple ([movMR (slot RAX 8) R11]++[movRR R15 R8;movRI R9 need])
    (fun u=>u=driverInitialPopped d need target) (fun u=>u=driverEntryReady d need target)).
  eapply triple_bind; [apply word_store_exact; [reflexivity|exact Second]|]; intros u ->.
  change (Triple ([movRR R15 R8]++[movRI R9 need])
    (fun u=>u=driverInitialWords d need target) (fun u=>u=driverEntryReady d need target)).
  eapply triple_bind; [apply driver_move_register|]; intros u ->.
  apply immediate_exact.
Qed.
Print Assumptions driver_entry_correct.
End AguaLDriverEntry.
