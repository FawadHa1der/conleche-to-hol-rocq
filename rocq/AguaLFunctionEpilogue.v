(** Actual frame release and RET, restoring the caller stack pointer from
    the concrete return-address word. The frame round trip is modulo 2^64. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64ReturnHoare
  AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLStackFrames AguaLFunctionPrologue.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64ReturnHoare
  AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLStackFrames AguaLFunctionPrologue.
Set Implicit Arguments.
Module AguaLFunctionEpilogue.
Theorem functionEpilogue_correct fd d entrySP target :
  (if frameless fd then regs d RSP else add (regs d RSP) (W (8*Z.of_nat (functionFrame fd))))=entrySP ->
  load 8 (dmem d) entrySP=Some (U target) ->
  ReturnTriple (functionEpilogue fd) target (fun t=>t=d)
    (fun t=>RegValue (oneReg RSP) d t RSP (add entrySP (W 8))).
Proof.
  intros SP Address; unfold functionEpilogue; destruct (frameless fd) eqn:NoFrame.
  - eapply return_weaken; [intros t E; exact E| |apply return_instruction; rewrite SP; exact Address].
    intros t V; rewrite <-SP; exact V.
  - eapply return_prefix_bind; [apply releaseFrame_correct|].
    intros mid Released; eapply return_weaken; [intros t E; exact E| |apply return_instruction].
    + intros t Returned; constructor.
      * eapply rf_weaken with (A:=regUnion (oneReg RSP) (oneReg RSP)); [intros r [R|R]; exact R|eapply rf_trans; [exact (rv_frame Released)|exact (rv_frame Returned)]].
      * rewrite (rv_value Returned),(rv_value Released),SP; reflexivity.
    + rewrite (rf_memory (rv_frame Released)),(rv_value Released),SP; exact Address.
Qed.
Theorem functionEpilogue_restores fd d entrySP target : regs d RSP=frameBase fd entrySP ->
  load 8 (dmem d) entrySP=Some (U target) ->
  ReturnTriple (functionEpilogue fd) target (fun t=>t=d)
    (fun t=>RegValue (oneReg RSP) d t RSP (add entrySP (W 8))).
Proof.
  intros SP Address; apply functionEpilogue_correct; [|exact Address].
  unfold frameBase in SP; destruct (frameless fd); rewrite SP; [reflexivity|apply sub_add_restore].
Qed.
Print Assumptions functionEpilogue_restores.
End AguaLFunctionEpilogue.
