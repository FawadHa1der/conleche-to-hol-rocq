(** ca_check_seq's exact four-instruction global-update prefix. Updates
    are composed in emitted order, including when IDs are equal. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare AguaL AguaLTable AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiDescriptorMemory AguaLAbiStorePrefix
  AguaLAbiGlobalRepresentation AguaLAbiGlobalInstruction.
Import ListNotations X64Words X64 X64Hoare AguaLTable AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiDescriptorMemory AguaLAbiStorePrefix
  AguaLAbiGlobalRepresentation AguaLAbiGlobalInstruction.
Set Implicit Arguments.
Module AguaLAbiSequentialGlobals.
Local Opaque Triple.
Definition seqGlobalsCode G mode plo phi :=
  [abiGlobalWrite G plo RSI;abiGlobalWrite G phi RDX;movRI RAX (W 2);abiGlobalWrite G mode RAX].
Definition seqGlobalsState G mode plo phi d :=
  abiWritten G mode (W 2)
    (setReg (abiWritten G phi (regs d RDX) (abiWritten G plo (regs d RSI) d)) RAX (W 2)).
Definition seqGlobalsMem m mode plo phi lo hi :=
  AguaL.setGlobal (AguaL.setGlobal (AguaL.setGlobal m plo lo) phi hi) mode (W 2).
Lemma seq_written_register G g value d r : regs (abiWritten G g value d) r=regs d r.
Proof. reflexivity. Qed.
Lemma seq_register_memory d r value : dmem (setReg d r value)=dmem d.
Proof. reflexivity. Qed.
Theorem seq_globals_correct G m mode plo phi d : LayoutOk G -> MemRel G m (dmem d) ->
  AbiDescriptors G (dmem d) ->
  (mode<ng (layoutTable G))%nat -> (plo<ng (layoutTable G))%nat -> (phi<ng (layoutTable G))%nat ->
  regs d R8=address (tableAddress G) ->
  Triple (seqGlobalsCode G mode plo phi) (fun u=>u=d)
    (fun u=>u=seqGlobalsState G mode plo phi d /\
      MemRel G (seqGlobalsMem m mode plo phi (regs d RSI) (regs d RDX)) (dmem u) /\
      AbiDescriptors G (dmem u)).
Proof.
  intros L M Descriptors Mode Lo Hi Base.
  unfold seqGlobalsCode.
  change [abiGlobalWrite G plo RSI;abiGlobalWrite G phi RDX;movRI RAX (W 2);abiGlobalWrite G mode RAX]
    with ([abiGlobalWrite G plo RSI]++[abiGlobalWrite G phi RDX]++[movRI RAX (W 2)]++[abiGlobalWrite G mode RAX]).
  eapply triple_bind.
  - exact (@abi_global_instruction G m plo RSI d L M Descriptors Lo Base).
  - intros first [-> [FirstMemory FirstDescriptors]].
    eapply triple_bind.
    + exact (@abi_global_instruction G (AguaL.setGlobal m plo (regs d RSI)) phi RDX
        (abiWritten G plo (regs d RSI) d) L FirstMemory FirstDescriptors Hi Base).
    + intros second [-> [SecondMemory SecondDescriptors]].
      rewrite (seq_written_register G plo (regs d RSI) d RDX) in SecondMemory,SecondDescriptors.
      eapply triple_bind with (Q:=fun u=>u=setReg
        (abiWritten G phi (regs d RDX) (abiWritten G plo (regs d RSI) d)) RAX (W 2)).
      * exact (@immediate_exact RAX (W 2)
          (abiWritten G phi (regs d RDX) (abiWritten G plo (regs d RSI) d))).
      * intros loaded ->.
        assert (ReadyBase:regs
          (setReg (abiWritten G phi (regs d RDX) (abiWritten G plo (regs d RSI) d)) RAX (W 2)) R8=
          address (tableAddress G)).
        { cbn [regs setReg]; rewrite putReg_other by discriminate; exact Base. }
        assert (ReadyMemory:MemRel G
          (AguaL.setGlobal (AguaL.setGlobal m plo (regs d RSI)) phi (regs d RDX))
          (dmem (setReg (abiWritten G phi (regs d RDX) (abiWritten G plo (regs d RSI) d)) RAX (W 2)))).
        { rewrite seq_register_memory; exact SecondMemory. }
        assert (ReadyDescriptors:AbiDescriptors G
          (dmem (setReg (abiWritten G phi (regs d RDX) (abiWritten G plo (regs d RSI) d)) RAX (W 2)))).
        { rewrite seq_register_memory; exact SecondDescriptors. }
        pose proof (@abi_global_instruction G
          (AguaL.setGlobal (AguaL.setGlobal m plo (regs d RSI)) phi (regs d RDX)) mode RAX
          (setReg (abiWritten G phi (regs d RDX) (abiWritten G plo (regs d RSI) d)) RAX (W 2))
          L ReadyMemory ReadyDescriptors Mode ReadyBase) as Last.
        cbn [regs setReg] in Last; rewrite putReg_same in Last.
        exact Last.
Qed.
Lemma seq_globals_fields G mode plo phi d :
  (forall r,r<>RAX -> regs (seqGlobalsState G mode plo phi d) r=regs d r) /\
  zmms (seqGlobalsState G mode plo phi d)=zmms d.
Proof.
  split; [intros r Other; cbn [seqGlobalsState abiWritten setMem setReg regs]; apply putReg_other,Other|reflexivity].
Qed.
Print Assumptions seq_globals_correct.
End AguaLAbiSequentialGlobals.
