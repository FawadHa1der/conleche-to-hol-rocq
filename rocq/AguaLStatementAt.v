(** Continuation refinement in a fixed emitted program. Calls need access
    to sibling function segments, so their compositional interface keeps
    the program and its concrete Host fixed across recursive subproofs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Layout AguaL AguaLCompileStmt AguaLStatementContract.
Import X64 X64Layout AguaLCompileStmt AguaLStatementContract.
Set Implicit Arguments.
Module AguaLStatementAt.
Definition StatementRefinesAt prog (h:Host prog) G c path p fuel l d F budget s := forall k K,
  Segment prog k (compileS c path s) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) s l) h (k+List.length (compileS c path s)) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Definition StatementExecRefinesAt prog (h:Host prog) G c path p fuel l d F budget s := forall k K,
  Segment prog k (compileS c path s) ->
  StatementConts G c F budget d (AguaL.exec p fuel s l) h (k+List.length (compileS c path s)) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Theorem statement_refines_at prog (h:Host prog) G c path p fuel l d F budget s :
  StatementRefines G c path p fuel l d F budget s -> StatementRefinesAt h G c path p fuel l d F budget s.
Proof. intros Refines; exact (Refines prog h). Qed.
Theorem statement_exec_refines_at prog (h:Host prog) G c path p fuel l d F budget s :
  StatementExecRefines G c path p fuel l d F budget s -> StatementExecRefinesAt h G c path p fuel l d F budget s.
Proof. intros Refines; exact (Refines prog h). Qed.
End AguaLStatementAt.
