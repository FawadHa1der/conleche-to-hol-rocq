(** The two actual scan loads: a source byte indexed by RAX, followed by
    its class byte indexed through the ROM descriptor and RDX. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame AguaL AguaLArrayMemory AguaLHeapView
  AguaLCompilerRead AguaLGenContract AguaLGenReadPrimitive AguaLCopyByteArrays AguaLScanSource.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame AguaLArrayMemory AguaLHeapView
  AguaLCompilerRead AguaLGenContract AguaLGenReadPrimitive AguaLCopyByteArrays AguaLScanSource.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanRead.
Definition scanRead off := [Instruction (MovZX8 RDX (Addr RCX (Some (RAX,Sc1)) 0));
  Instruction (MovZX8 RDX (Addr R15 (Some (RDX,Sc1)) off))].
Lemma scan_source_address d : addr d (Addr RCX (Some (RAX,Sc1)) 0)=W (U (regs d RCX)+U (regs d RAX)).
Proof. unfold addr; cbn [base index displacement scaleZ]; rewrite Z.add_0_r,Z.mul_1_l; reflexivity. Qed.
Lemma scan_class_address d off : addr d (Addr R15 (Some (RDX,Sc1)) off)=W (U (regs d R15)+off+U (regs d RDX)).
Proof. unfold addr; cbn [base index displacement scaleZ]; rewrite Z.mul_1_l; apply (f_equal W); lia. Qed.
Theorem scanRead_correct off d b value :
  load 1 (dmem d) (W (U (regs d RCX)+U (regs d RAX)))=Some (UB b) ->
  load 1 (dmem d) (W (U (regs d R15)+off+UB b))=Some (UB value) ->
  Triple (scanRead off) (fun t=>t=d) (fun t=>RegValue (oneReg RDX) d t RDX (W (UB value))).
Proof.
  intros Byte Class; change (Triple ([readAny Read8 RDX (Addr RCX (Some (RAX,Sc1)) 0)]++
    [readAny Read8 RDX (Addr R15 (Some (RDX,Sc1)) off)]) (fun t=>t=d)
    (fun t=>RegValue (oneReg RDX) d t RDX (W (UB value)))).
  eapply triple_bind; [apply (@readAny_correct Read8 RDX _ d (W (UB b)))|].
  - change (load 1 (dmem d) (addr d (Addr RCX (Some (RAX,Sc1)) 0))=Some (U (W (UB b)))).
    rewrite scan_source_address,byte_word_value; exact Byte.
  - intros mid Read; eapply triple_weaken; [intros t Eq; exact Eq| |apply (@readAny_correct Read8 RDX _ mid (W (UB value)))].
    + intros t ClassRead; constructor; [eapply frame_continue; [exact (rv_frame Read)|exact (rv_frame ClassRead)|auto]|exact (rv_value ClassRead)].
    + change (load 1 (dmem mid) (addr mid (Addr R15 (Some (RDX,Sc1)) off))=Some (U (W (UB value)))).
      rewrite scan_class_address,(rf_memory (rv_frame Read)),(rv_value Read),!byte_word_value,
        (rf_regs (rv_frame Read) R15 ltac:(unfold oneReg; discriminate)); exact Class.
Qed.
Lemma class_address_base d off b : W (U (regs d R15)+off+UB b)=W (U (descriptor d off)+UB b).
Proof. unfold descriptor,AguaLCompilerLeaf.AguaLCompilerLeaf.slot,addr; cbn [base index displacement]; rewrite Z.add_0_r,U_W,W_add_mod; reflexivity. Qed.
Theorem scanRead_arrays off d bs classes b : BytesAt (dmem d) bs (regs d RCX) ->
  BytesAt (dmem d) classes (descriptor d off) -> List.length classes=256%nat ->
  AguaL.getZ bs (U (regs d RAX))=Some b ->
  Triple (scanRead off) (fun t=>t=d)
    (fun t=>RegValue (oneReg RDX) d t RDX (W (UB (AguaL.getD (B 0) classes (UB b))))).
Proof.
  intros Bytes Classes Size Read; destruct (@scan_class_defined classes b Size) as [value Class].
  unfold AguaL.getD; rewrite Class; apply (@scanRead_correct off d b value).
  - apply byte_array_read with (xs:=bs); assumption.
  - rewrite class_address_base; apply byte_array_read with (xs:=classes); assumption.
Qed.
Print Assumptions scanRead_arrays.
End AguaLScanRead.
