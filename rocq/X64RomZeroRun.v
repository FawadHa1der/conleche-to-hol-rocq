(** The pinned "intern_zero" entry, its actual argument list and the
    two source interpretations of the same linked numeric trace. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64AbiMemRelHidden X64InternalImage X64ReservedRun X64RomZeroBytes X64RomZeroCall
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLPhysicalLayout
  AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart026.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution
  X64AbiMemRelHidden X64InternalImage X64ReservedRun X64RomZeroBytes X64RomZeroCall
  AguaLCompileContext AguaLFunctionAllocation AguaLPhysicalLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomZeroRun.

Lemma zero_lookup : AguaL.lookup AguaCheckerInlinedProgram "intern_zero" = Some AguaCheckerInlinedFn0833.
Proof. reflexivity. Qed.
Lemma zero_label b : checkerLabel b (functionLabel "intern_zero") = internZeroPC b.
Proof.
  refine (indexed_pc "ca_f_intern_zero" 625932 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.
Lemma zero_frame : functionFrame AguaCheckerInlinedFn0833 = 6%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma zero_results : statementResults (AguaL.body AguaCheckerInlinedFn0833) = 1%nat.
Proof. reflexivity. Qed.

Local Opaque checkerTable AguaCheckerInlinedProgram.
Definition zeroInline h := reservedInline "intern_zero" [] h.
Definition zeroOriginal h := reservedOriginal "intern_zero" [] h.
Definition ZeroExit b G h s final :=
  ReservedExit b G "intern_zero" AguaCheckerInlinedFn0833 [] h s (afterZero b) final.
Definition ZeroOutcome b G h s final :=
  ReservedOutcome b G "intern_zero" [] h s (afterZero b) final.

Theorem run_zero b G h d s :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  U (regs d R14) <= 4611686018427366514 -> ZeroEntry b G h d s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    ZeroExit b G h s final.
Proof.
  exact (run_reserved_internal b G "intern_zero" AguaCheckerInlinedFn0833 h 1 false
    (internZeroPC b) (afterZero b) d s zero_lookup (zero_label b) eq_refl
    ltac:(rewrite zero_frame; lia)).
Qed.

Theorem zero_cases b G h s final :
  ZeroExit b G h s final -> ZeroOutcome b G h s final.
Proof.
  exact (reserved_cases b G "intern_zero" AguaCheckerInlinedFn0833 [] h s (afterZero b) final
    zero_results).
Qed.

End X64RomZeroRun.
