(** Actual program WF and result-tree metadata at source lookups. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLCompilerWF AguaLResultsTableFacts.
Import ListNotations AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLCompilerWF AguaLResultsTableFacts.
Set Implicit Arguments.
Module AguaLProgramFunctionFacts.
Lemma function_lookup_member p f fd : AguaL.lookup p f=Some fd -> In (f,fd) p.
Proof.
  induction p as [|[g gd] p IH]; cbn [AguaL.lookup]; [discriminate|].
  destruct (String.eqb f g) eqn:Eq.
  - apply String.eqb_eq in Eq; subst g; intro Found; inversion Found; left; reflexivity.
  - intro Found; right; apply IH,Found.
Qed.
Theorem program_function_wf p t f fd : programWF t p=true -> AguaL.lookup p f=Some fd -> functionWF p t fd=true.
Proof.
  intros WF Lookup; unfold programWF in WF; rewrite !andb_true_iff in WF; destruct WF as [[All _] _].
  exact (proj1 (forallb_forall _ _) All (f,fd) (@function_lookup_member p f fd Lookup)).
Qed.
Theorem function_result_lookup p t table default stacks caller cd f fd : programWF t p=true -> AguaL.lookup p f=Some fd ->
  functionResults (functionContext table default (resultsTable p) stacks caller cd) f=statementResults (AguaL.body fd).
Proof. apply results_table_lookup. Qed.
Print Assumptions program_function_wf.
Print Assumptions function_result_lookup.
End AguaLProgramFunctionFacts.
