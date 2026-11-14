(** Exact congruence of executable declaration guards in pointwise reads.
    This includes literal support and the precise rejection category. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedGuards CachedIndexedInference CachedIndexedValues.
Unset Implicit Arguments.
Module CachedViewGuards.
Import BlockInstallation.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Same:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem literals:CachedIndexedInference.natLitSupportedF a=CachedIndexedInference.natLitSupportedF b /\
 CachedIndexedInference.strLitSupportedF a=CachedIndexedInference.strLitSupportedF b.
Proof.
 unfold CachedIndexedInference.strLitSupportedF,CachedIndexedInference.natLitSupportedF;rewrite !Same;split;reflexivity.
Qed.
Lemma resolved_list ns:forallb(fun n=>isSome(SourceIndex.find a n))ns=forallb(fun n=>isSome(SourceIndex.find b n))ns.
Proof. induction ns;cbn[forallb];[reflexivity|rewrite Same,IHns;reflexivity]. Qed.
Theorem resolution e:CachedGuards.constsResolveFP a e=CachedGuards.constsResolveFP b e.
Proof.
 induction e;cbn[CachedGuards.constsResolveFP];try reflexivity;try congruence.
 - destruct l;apply resolved_list.
Qed.
Theorem unresolved e:CachedIndexedValues.unresolved a e=CachedIndexedValues.unresolved b e.
Proof. unfold CachedIndexedValues.unresolved;rewrite(proj2 literals);reflexivity. Qed.
Theorem header cv:CachedIndexedValues.header a cv=CachedIndexedValues.header b cv.
Proof. unfold CachedIndexedValues.header;rewrite Same,resolution,unresolved;reflexivity. Qed.
Theorem value cv val:CachedIndexedValues.valueGuards a cv val=CachedIndexedValues.valueGuards b cv val.
Proof. unfold CachedIndexedValues.valueGuards;rewrite resolution,unresolved;reflexivity. Qed.
End Reads.
End CachedViewGuards.
Print Assumptions CachedViewGuards.header.
Print Assumptions CachedViewGuards.value.
