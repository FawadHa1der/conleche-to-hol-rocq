(** Finite scan-loop invariant and its preservation by the real scan
    iteration. Remaining distance is an ordinary natural induction measure. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegFrame AguaL AguaLArrayMemory AguaLHeapView AguaLOperands
  AguaLGenObserve AguaLByteCommand AguaLCopyWordArrays AguaLScanAdvance AguaLScanIteration.
Import ListNotations X64Words X64 X64RegFrame AguaLArrayMemory AguaLHeapView AguaLOperands
  AguaLGenObserve AguaLByteCommand AguaLCopyWordArrays AguaLScanAdvance AguaLScanIteration.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanInvariant.
Record ScanLoopPre bs classes off endOp d endValue n : Prop := {
  sl_bytes : BytesAt (dmem d) bs (regs d RCX);
  sl_classes : BytesAt (dmem d) classes (descriptor d off);
  sl_table_size : List.length classes=256%nat;
  sl_end : operandValue d endOp=Some endValue;
  sl_free : OperandFree scanRegs endOp;
  sl_distance : U endValue=U (regs d RAX)+Z.of_nat n;
  sl_limit : U endValue<=Z.of_nat (List.length bs)
}.
Lemma scan_current_defined bs classes off endOp d endValue n : ScanLoopPre bs classes off endOp d endValue (Datatypes.S n) ->
  exists b,AguaL.getZ bs (U (regs d RAX))=Some b.
Proof. intro P; apply getZ_exists_bound; pose proof (sl_distance P); pose proof (sl_limit P); pose proof (U_range (regs d RAX)); rewrite Nat2Z.inj_succ in H; lia. Qed.
Lemma scan_index_room bs classes off endOp d endValue n : ScanLoopPre bs classes off endOp d endValue (Datatypes.S n) ->
  U (regs d RAX)+1<wordModulus.
Proof. intro P; pose proof (sl_distance P); pose proof (U_range endValue); rewrite Nat2Z.inj_succ in H; lia. Qed.
Lemma scan_back_count bs classes off endOp d endValue n : ScanLoopPre bs classes off endOp d endValue (Datatypes.S n) ->
  Z.ltb (U (add (regs d RAX) (W 1))) (U endValue)=Nat.ltb 0 n.
Proof.
  intro P; rewrite index_next_unsigned by exact (scan_index_room P); rewrite (sl_distance P),Nat2Z.inj_succ.
  destruct n as [|n]; cbn [Nat.ltb]; [apply Z.ltb_ge|apply Z.ltb_lt]; lia.
Qed.
Theorem scan_tail_pre bs classes off endOp d t endValue n b : ScanLoopPre bs classes off endOp d endValue (Datatypes.S n) ->
  ScanIterationResult classes b d t -> classZero classes b=true -> ScanLoopPre bs classes off endOp t endValue n.
Proof.
  intros P Step Zero; pose proof (scan_iteration_frame Step) as Frame; constructor.
  - rewrite (rf_memory Frame),(rf_regs Frame RCX ltac:(unfold scanRegs,regUnion,oneReg; intuition discriminate)); exact (sl_bytes P).
  - rewrite (rf_memory Frame),(@descriptor_regFrame scanRegs d t off Frame ltac:(unfold scanRegs,regUnion,oneReg; intuition discriminate)); exact (sl_classes P).
  - exact (sl_table_size P).
  - rewrite (operand_regFrame endOp Frame (sl_free P)); exact (sl_end P).
  - exact (sl_free P).
  - rewrite (scan_iteration_index Step),Zero,index_next_unsigned by exact (scan_index_room P).
    pose proof (sl_distance P); rewrite Nat2Z.inj_succ in H; lia.
  - exact (sl_limit P).
Qed.
Print Assumptions scan_tail_pre.
End AguaLScanInvariant.
