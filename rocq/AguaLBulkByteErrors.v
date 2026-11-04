(** Both byte-source range failures take the real ca_error jump before
    source-base construction and before any copy data store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64ExitHoare AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLCompileContext AguaLAllocationFacts AguaLBulkOperands AguaLBulkLength
  AguaLBulkByteSource AguaLBulkByteSetup.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64ExitHoare AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLCompileContext AguaLAllocationFacts AguaLBulkOperands AguaLBulkLength
  AguaLBulkByteSource AguaLBulkByteSetup.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBulkByteErrors.
Theorem byteSetup_error c w l s i n d index count : AllocationGood c ->
  ByteSetupInputs c w l d s i n index count -> sourceLength l s<U index+U count ->
  Exits (byteSetup c s i n) "ca_error"%string (fun t=>t=d).
Proof.
  intros Good Input Bound; unfold byteSetup; eapply exits_prefix;
    [exact (@source_length_value (exprContext c) w l d s RAX (bsi_array Input))|].
  intros loaded Load; apply exits_suffix.
  assert (LI : ByteSetupInputs c w l loaded s i n index count).
  { eapply byte_inputs_frame with (A:=oneReg RAX); [exact Good|intros r Eq; left; exact Eq|exact (rv_frame Load)|exact Input]. }
  apply (@lenChk_error c i n loaded index count).
  - apply block_operand_value; [exact (bsi_index_wf LI)|exact (bsi_index LI)].
  - apply block_operand_value; [exact (bsi_count_wf LI)|exact (bsi_count LI)].
  - apply block_operand_rax_free,Good.
  - rewrite (rv_value Load),(@source_length_unsigned (exprContext c) w l d s (bsi_array Input)); exact Bound.
Qed.
Print Assumptions byteSetup_error.
End AguaLBulkByteErrors.
