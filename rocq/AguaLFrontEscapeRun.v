(** Actual scan-and-bulk-copy run, including all checked ranges and the
    exact memory update of the byte-to-word copy. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontEscapeLoopCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontEscapeLoopCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeRun.
Definition escapeScan m classes ending index := W(scanN (bytes m 243) classes (U index) (U ending)).
Definition escapeRunMemory m classes tier base ending index count :=
  copy8w m (tierA 0 tier) (add base count) (bytes m 243) index
    (Z.to_nat(U(sub (escapeScan m classes ending index) index))).
Local Opaque word byte U W add sub scanN.
Theorem escape_run_body p k classes s signal final :
  step p k (escapeRunCode classes) s=Ok(signal,final) ->
  signal=Normal /\
  heap final=escapeRunMemory (heap s) classes (locals s 9) (locals s 10) (locals s 1) (locals s 4) (locals s 3) /\
  locals final 4=escapeScan (heap s) classes (locals s 1) (locals s 4) /\
  locals final 3=add (locals s 3) (sub (escapeScan (heap s) classes (locals s 1) (locals s 4)) (locals s 4)) /\
  (U(locals s 4)<=U(locals s 1) /\ U(locals s 1)<=Z.of_nat(List.length(bytes(heap s) 243))) /\
  (forall n,n<>3%nat -> n<>4%nat -> n<>8%nat -> n<>11%nat -> n<>12%nat -> locals final n=locals s n).
Proof.
  intro Run;cbn [escapeRunCode step evalE evalC evalWarr evalCmp evalBin src8 bind setLoc setHeap locals heap Nat.eqb] in Run.
  destruct((U(locals s 4)<=?U(locals s 1)) && (U(locals s 1)<=?Z.of_nat(List.length(bytes(heap s) 243)))) eqn:Scan;
    cbn [bind] in Run;[|discriminate].
  repeat match type of Run with context[if ?test then _ else _] => destruct test eqn:?;
    cbn [step evalE evalC evalWarr evalCmp evalBin src8 bind setLoc setHeap locals heap Nat.eqb] in Run;try discriminate end.
  injection Run as Signal Output;subst signal final.
  split;[reflexivity|].
  split;[reflexivity|].
  split;[reflexivity|].
  split;[reflexivity|].
  split.
  - apply andb_true_iff in Scan;destruct Scan as [Start End];split;apply Z.leb_le;assumption.
  - intros n N3 N4 N8 N11 N12;cbn [setLoc setHeap locals].
    rewrite (proj2(Nat.eqb_neq n 4) N4),(proj2(Nat.eqb_neq n 3) N3),
      (proj2(Nat.eqb_neq n 12) N12),(proj2(Nat.eqb_neq n 11) N11),(proj2(Nat.eqb_neq n 8) N8);reflexivity.
Qed.
Print Assumptions escape_run_body.
End AguaLFrontEscapeRun.
