(** The real MOV [r8+globOff], source-register instruction, with its exact
    machine state and reconstructed source heap. No phase is a primitive. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64Hoare X64StoreValues
  AguaL AguaLTable AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLAbiDescriptorMemory AguaLAbiGlobalRepresentation.
Import ListNotations X64Words X64 X64Parse X64Memory X64Hoare X64StoreValues AguaLTable
  AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiDescriptorMemory AguaLAbiGlobalRepresentation.
Set Implicit Arguments.
Module AguaLAbiGlobalInstruction.
Definition abiGlobalWrite G g r := movMR (slot R8 (globOff (layoutTable G) g)) r.
Lemma abi_global_instruction_address G g d : regs d R8=address (tableAddress G) ->
  addr d (slot R8 (globOff (layoutTable G) g))=address (globalAddress G g).
Proof.
  intro Base; unfold addr,slot; cbn [base index displacement]; rewrite Base,Z.add_0_r.
  unfold address; rewrite U_W,W_add_mod,global_offset; reflexivity.
Qed.
Theorem abi_global_instruction G m g r d : LayoutOk G -> MemRel G m (dmem d) ->
  AbiDescriptors G (dmem d) -> (g<ng (layoutTable G))%nat ->
  regs d R8=address (tableAddress G) ->
  Triple [abiGlobalWrite G g r] (fun u=>u=d)
    (fun u=>u=abiWritten G g (regs d r) d /\
      MemRel G (AguaL.setGlobal m g (regs d r)) (dmem u) /\ AbiDescriptors G (dmem u)).
Proof.
  intros L M Descriptors Gg Base.
  pose proof (@abi_global_instruction_address G g d Base) as Address.
  eapply triple_weaken with (Q:=fun u=>u=storedValue 8 d (slot R8 (globOff (layoutTable G) g)) (regs d r)).
  - intros u Same; exact Same.
  - intros u ->; unfold storedValue; rewrite Address; split; [reflexivity|split].
    + apply abi_written_memory; assumption.
    + eapply abi_written_descriptors; eassumption.
  - unfold abiGlobalWrite,movMR; eapply word_store_exact; [reflexivity|].
    rewrite Address; exists (U (AguaL.globals m g)); exact (mem_global M Gg).
Qed.
Print Assumptions abi_global_instruction.
End AguaLAbiGlobalInstruction.
