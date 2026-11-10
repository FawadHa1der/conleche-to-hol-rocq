(** A complete actual ABI setup store, including its MOV/ADD prefix and
    physical eight-byte write. Ownership is required only for that cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame X64StoreValues
  AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLGenContract AguaLAbiStores AguaLAbiStorePrefix.
Import ListNotations X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame X64StoreValues
  AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLGenContract AguaLAbiStores AguaLAbiStorePrefix.
Set Implicit Arguments.
Module AguaLAbiStoreStep.
Definition setupAddress d off := W (U (regs d R8)+Z.of_nat off).
Record SetupStored off v before after : Prop := {
  setup_store_frame : FullFrame (oneReg RAX) (region (setupAddress before off) 8) before after;
  setup_store_memory : dmem after=store 8 (dmem before) (setupAddress before off) (U (setupValueOf (regs before) v))
}.
Lemma setup_address_frame d t off : RegFrame (oneReg RAX) d t ->
  addr t (slot R8 (Z.of_nat off))=setupAddress d off.
Proof.
  intro Frame; unfold addr,slot,setupAddress; cbn [base index displacement].
  rewrite (rf_regs Frame R8) by discriminate; rewrite Z.add_0_r; reflexivity.
Qed.
Theorem setup_store_correct off v d : (exists old,load 8 (dmem d) (setupAddress d off)=Some old) ->
  Triple (setupCode off v) (fun t=>t=d) (fun t=>SetupStored off v d t).
Proof.
  intro Owned; rewrite setup_code_split; eapply triple_bind; [apply setup_value_correct|].
  intros ready Value; pose proof (rv_frame Value) as Frame.
  pose proof (@setup_address_frame d ready off Frame) as Address.
  eapply triple_weaken with (Q:=fun t=>t=storedValue 8 ready (slot R8 (Z.of_nat off)) (setupValueOf (regs d) v)).
  - intros t E; exact E.
  - intros t ->; constructor.
    + eapply full_trans_same; [apply full_from_register; exact Frame|].
      eapply full_weaken with (A:=fun _=>False) (B:=region (addr ready (slot R8 (Z.of_nat off))) 8).
      * intros r Impossible; contradiction.
      * rewrite Address; auto.
      * apply store_value_frame.
    + unfold storedValue; cbn [dmem setMem]; rewrite Address,(rf_memory Frame); reflexivity.
  - eapply word_store_exact; [cbn [operandValue]; rewrite (rv_value Value); reflexivity|].
    rewrite Address,(rf_memory Frame); exact Owned.
Qed.
Print Assumptions setup_store_correct.
End AguaLAbiStoreStep.
