(** Actual resultsTree/resultsTable construction agrees with source lookup.
    Program WF discharges insertion success through the byte-name codec;
    no result-count table correspondence premise remains. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool NArith.NArith.
From ConLeche Require Import AguaL AguaLFunctionAllocation AguaLFunctionTrees AguaLFunctionTreeFacts AguaLFunctionNames AguaLCompilerWF.
Import ListNotations AguaLFunctionAllocation AguaLFunctionTrees AguaLFunctionTreeFacts AguaLFunctionNames AguaLCompilerWF.
Set Implicit Arguments.
Module AguaLResultsTableFacts.
Lemma results_tree_away p t f : resultsTree p=Some t -> ~In f (map fst p) -> treeFind (nameCode f) t=None.
Proof.
  revert t; induction p as [|[g fd] p IH]; intros t Built Away; cbn [resultsTree] in Built.
  - inversion Built; reflexivity.
  - destruct (resultsTree p) as [tail|] eqn:Tail; [|discriminate].
    rewrite (@tree_insert_other tail (nameCode g) (statementResults (AguaL.body fd)) t (nameCode f)); [apply IH| |exact Built].
    + reflexivity.
    + intro Member; apply Away; right; exact Member.
    + intro Same; apply name_code_injective in Same; subst g; apply Away; left; reflexivity.
Qed.
Lemma results_tree_exists p : NoDup (map fst p) -> exists t,resultsTree p=Some t.
Proof.
  induction p as [|[f fd] p IH]; intro Unique; [exists TLeaf; reflexivity|].
  inversion Unique as [|head tail Fresh Rest]; subst.
  destruct (IH Rest) as [t Built].
  destruct (@tree_insert_exists t (nameCode f) (statementResults (AguaL.body fd))
    (@results_tree_away p t f Built Fresh)) as [u Insert].
  exists u; cbn [resultsTree]; rewrite Built; exact Insert.
Qed.
Lemma results_tree_lookup p t f fd : resultsTree p=Some t -> AguaL.lookup p f=Some fd ->
  treeFind (nameCode f) t=Some (statementResults (AguaL.body fd)).
Proof.
  revert t; induction p as [|[g gd] p IH]; intros t Built Found; [discriminate|].
  cbn [resultsTree] in Built; destruct (resultsTree p) as [tail|] eqn:Tail; [|discriminate].
  cbn [AguaL.lookup] in Found; destruct (String.eqb f g) eqn:Name.
  - apply String.eqb_eq in Name; subst g; inversion Found; subst gd; eapply tree_insert_find,Built.
  - pose proof (IH tail eq_refl Found) as Value.
    rewrite (@tree_insert_other tail (nameCode g) (statementResults (AguaL.body gd)) t (nameCode f)); [exact Value| |exact Built].
    intro Same; pose proof (@tree_insert_fresh tail (nameCode g) (statementResults (AguaL.body gd)) t Built) as Fresh.
    rewrite Same,Value in Fresh; discriminate.
Qed.
Theorem names_unique_nodup names : namesUnique names=true -> NoDup names.
Proof.
  induction names as [|f names IH]; cbn [namesUnique]; intro Unique; [constructor|].
  apply andb_true_iff in Unique; destruct Unique as [Fresh Rest]; apply negb_true_iff in Fresh; constructor; [|apply IH,Rest].
  intro Member; assert (Present:existsb (String.eqb f) names=true).
  { apply existsb_exists; exists f; split; [exact Member|apply String.eqb_refl]. }
  congruence.
Qed.
Theorem results_table_lookup p t f fd default : programWF t p=true -> AguaL.lookup p f=Some fd ->
  resultOf (resultsTable p) default f=statementResults (AguaL.body fd).
Proof.
  intros WF Lookup; unfold programWF in WF; rewrite !andb_true_iff in WF; destruct WF as [[_ Unique] _].
  destruct (@results_tree_exists p (@names_unique_nodup (map fst p) Unique)) as [table Built].
  unfold resultsTable,resultOf; rewrite Built,(@results_tree_lookup p table f fd Built Lookup); reflexivity.
Qed.
Print Assumptions results_table_lookup.
End AguaLResultsTableFacts.
