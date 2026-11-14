(** Successful execution retains the real source and destination checks of
    the optimized plain-byte copy.  The unguarded memory model alone does
    not imply these bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL
  AguaLFrontEscapeLoopCode AguaLFrontEscapeRun.
Import X64Words X64CompilerBin AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeRunChecks.
Definition EscapeRunChecked m classes tier base ending index count :=
  U index<=U ending /\ U ending<=Z.of_nat(List.length(bytes m 243)) /\
  blockBound (add base count) (sub (escapeScan m classes ending index) index)
    (words m (tierA 0 tier))=true /\
  blockBound index (sub (escapeScan m classes ending index) index) (bytes m 243)=true.
Local Opaque word byte U W add sub scanN.
Theorem escape_run_checked p k classes s signal final :
  step p k (escapeRunCode classes) s=Ok(signal,final) ->
  EscapeRunChecked (heap s) classes (locals s 9) (locals s 10)
    (locals s 1) (locals s 4) (locals s 3).
Proof.
  intro Run;cbn [escapeRunCode step evalE evalC evalWarr evalCmp evalBin src8 bind setLoc setHeap locals heap Nat.eqb] in Run.
  destruct((U(locals s 4)<=?U(locals s 1)) && (U(locals s 1)<=?Z.of_nat(List.length(bytes(heap s) 243)))) eqn:Scan;
    cbn [bind] in Run;[|discriminate].
  repeat match type of Run with context[if ?test then _ else _] => destruct test eqn:?;
    cbn [step evalE evalC evalWarr evalCmp evalBin src8 bind setLoc setHeap locals heap Nat.eqb] in Run;try discriminate end.
  unfold EscapeRunChecked,escapeScan.
  apply andb_true_iff in Scan;destruct Scan as [Start End].
  split;[apply Z.leb_le;exact Start|].
  split;[apply Z.leb_le;exact End|].
  match goal with H : _ && _ = true |- _ => exact (proj1 (andb_true_iff _ _) H) end.
Qed.
Print Assumptions escape_run_checked.
End AguaLFrontEscapeRunChecks.
