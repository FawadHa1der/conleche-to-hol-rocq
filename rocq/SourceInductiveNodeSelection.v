(** Installing constructors preserves the inductive view used to select
    stored node families. Universe names are compared only for an actual
    selected inductive; arbitrary new noninductive entries are allowed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax StoredLfpDatum StoredFamilySelection SourceNodeList NestedContextReindex.
Unset Implicit Arguments.
Module SourceInductiveNodeSelection.
Section Selection.
Context{V:Type}.
Variables(env next:Env)(blocks:list(StoredLfpDatum.Data V)).
Hypothesis inds:forall n,NestedContextReindex.indView(Env_find env n)=NestedContextReindex.indView(Env_find next n).
Theorem selection:forall n,StoredFamilySelection.select env blocks n=StoredFamilySelection.select next blocks n.
Proof.
  intro n;pose proof(inds n)as same;unfold StoredFamilySelection.select,NestedContextReindex.indView in *.
  destruct(Env_find env n)as[ci|];[destruct ci|];destruct(Env_find next n)as[ci'|];try destruct ci';
    try discriminate;try reflexivity;inversion same;subst;reflexivity.
Qed.
Theorem selected:forall own n,SourceNodeList.selected own blocks env n=SourceNodeList.selected own blocks next n.
Proof. intros;unfold SourceNodeList.selected;rewrite selection;reflexivity. Qed.
Theorem level_names:forall n datum,StoredFamilySelection.select env blocks n=Some datum->
  SourceNodeList.levelParams env n=SourceNodeList.levelParams next n.
Proof.
  intros n datum selected;pose proof(inds n)as same;unfold StoredFamilySelection.select in selected.
  unfold SourceNodeList.levelParams,NestedContextReindex.indView in *.
  destruct(Env_find env n)as[ci|];[destruct ci|];try discriminate.
  destruct(Env_find next n)as[ci'|];[destruct ci'|];try discriminate;inversion same;subst;reflexivity.
Qed.
Theorem datum:forall own ns b,SourceNodeList.datum own blocks env ns b=SourceNodeList.datum own blocks next ns b.
Proof. intros own ns[|i];[reflexivity|apply selected]. Qed.
End Selection.
End SourceInductiveNodeSelection.
Print Assumptions SourceInductiveNodeSelection.level_names.
