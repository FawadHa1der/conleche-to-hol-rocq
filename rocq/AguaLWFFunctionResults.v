(** The actual statement WF check bounds every explicit function result;
    the compiler's maximum result count therefore fits the physical table. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLTable AguaLCompilerWF AguaLFunctionAllocation.
Import AguaLTable AguaLCompilerWF AguaLFunctionAllocation.
Set Implicit Arguments.
Module AguaLWFFunctionResults.
Theorem statement_results_wf p nl t s : stmtWF p nl t s=true -> (statementResults s<=nres t)%nat.
Proof.
  induction s; cbn [stmtWF statementResults]; intro WF; try lia.
  - apply andb_true_iff in WF; destruct WF as [A B]; specialize (IHs1 A); specialize (IHs2 B); lia.
  - rewrite !andb_true_iff in WF; destruct WF as [[_ A] B]; specialize (IHs1 A); specialize (IHs2 B); lia.
  - apply andb_true_iff in WF; apply IHs,WF.
  - apply andb_true_iff in WF; apply Nat.leb_le; exact (proj2 WF).
Qed.
Theorem function_results_wf p t fd : functionWF p t fd=true -> (statementResults (AguaL.body fd)<=nres t)%nat.
Proof. intros WF; apply statement_results_wf with (p:=p) (nl:=AguaL.nlocals fd); exact (proj1 (proj2 (@functionWF_parts p t fd WF))). Qed.
Print Assumptions function_results_wf.
End AguaLWFFunctionResults.
