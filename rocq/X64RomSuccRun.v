(** The pinned "intern_succ" entry, its actual argument list and the
    two source interpretations of the same linked numeric trace. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64AbiMemRelHidden X64InternalImage X64ReservedRun X64RomSuccBytes X64RomSuccCall
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLPhysicalLayout
  AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart026.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution
  X64AbiMemRelHidden X64InternalImage X64ReservedRun X64RomSuccBytes X64RomSuccCall
  AguaLCompileContext AguaLFunctionAllocation AguaLPhysicalLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomSuccRun.

Lemma succ_lookup : AguaL.lookup AguaCheckerInlinedProgram "intern_succ" = Some AguaCheckerInlinedFn0832.
Proof. reflexivity. Qed.
Lemma succ_label b : checkerLabel b (functionLabel "intern_succ") = internSuccPC b.
Proof.
  refine (indexed_pc "ca_f_intern_succ" 625582 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.
Lemma succ_frame : functionFrame AguaCheckerInlinedFn0832 = 7%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma succ_results : statementResults (AguaL.body AguaCheckerInlinedFn0832) = 1%nat.
Proof. reflexivity. Qed.

Local Opaque checkerTable AguaCheckerInlinedProgram.
Definition succInline d h := reservedInline "intern_succ" [regs d RAX] h.
Definition succOriginal d h := reservedOriginal "intern_succ" [regs d RAX] h.
Definition SuccExit b G h d s final :=
  ReservedExit b G "intern_succ" AguaCheckerInlinedFn0832 [regs d RAX] h s (afterSucc b) final.
Definition SuccOutcome b G h d s final :=
  ReservedOutcome b G "intern_succ" [regs d RAX] h s (afterSucc b) final.

Theorem run_succ b G h d s :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  U (regs d R14) <= 4611686018427366514 -> SuccEntry b G h d s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    SuccExit b G h d s final.
Proof.
  exact (run_reserved_internal b G "intern_succ" AguaCheckerInlinedFn0832 h 2 true
    (internSuccPC b) (afterSucc b) d s succ_lookup (succ_label b) eq_refl
    ltac:(rewrite succ_frame; lia)).
Qed.

Theorem succ_cases b G h d s final :
  SuccExit b G h d s final -> SuccOutcome b G h d s final.
Proof.
  exact (reserved_cases b G "intern_succ" AguaCheckerInlinedFn0832 [regs d RAX] h s (afterSucc b) final
    succ_results).
Qed.

End X64RomSuccRun.
