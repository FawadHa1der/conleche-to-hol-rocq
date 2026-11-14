(** Exact cached declaration type/value/group checks at equal views. *)
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedDeclarationChecks CachedIndexedValues
 CachedPointwise CachedViewGuards CachedViewBinders CachedViewKnot.
Unset Implicit Arguments.
Module CachedViewDeclarations.
Import CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem type_check cv:Same(CachedDeclarationChecks.typeI p cv)(CachedDeclarationChecks.typeI q cv).
Proof.
 unfold CachedDeclarationChecks.typeI;apply bind_same;[apply(infer p q Calls)|intro tty].
 apply CachedViewBinders.sort;exact Calls.
Qed.
Theorem value_check cv val:Same(CachedDeclarationChecks.valueI p cv val)(CachedDeclarationChecks.valueI q cv val).
Proof.
 unfold CachedDeclarationChecks.valueI;apply bind_same;[apply(infer p q Calls)|intro vt].
 apply bind_same;[apply(equal p q Calls)|intro;apply reflexive].
Qed.
Theorem constant cv:Same(CachedIndexedValues.constant p a cv)(CachedIndexedValues.constant q b cv).
Proof.
 unfold CachedIndexedValues.constant;rewrite(CachedViewGuards.header a b Read).
 apply bind_same;[apply reflexive|intro];apply bind_same;[apply type_check|intro;apply reflexive].
Qed.
Theorem value cv val:Same(CachedIndexedValues.value p a cv val)(CachedIndexedValues.value q b cv val).
Proof.
 unfold CachedIndexedValues.value;rewrite(CachedViewGuards.value a b Read).
 apply bind_same;[apply reflexive|intro;apply value_check].
Qed.
Theorem check cv val:Same(CachedIndexedValues.check p a cv val)(CachedIndexedValues.check q b cv val).
Proof. unfold CachedIndexedValues.check;apply bind_same;[apply constant|intro;apply value]. Qed.
Theorem group g:Same(CachedIndexedValues.group p a g)(CachedIndexedValues.group q b g).
Proof.
 unfold CachedIndexedValues.group;apply bind_same;[apply type_check|intro u].
 apply bind_same;[|intro;apply value_check].
 unfold CachedIndexedValues.theoremGuards;rewrite(CachedViewGuards.value a b Read);apply reflexive.
Qed.
End Calls.
Theorem run mode a b cv val:(forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.findTable a n=SourceIndex.findTable b n)->
 CachedIndexedValues.run mode a cv val=CachedIndexedValues.run mode b cv val.
Proof.
 intros Read Table;apply check;[apply CachedViewKnot.core;assumption|exact Read].
Qed.
Theorem run_group mode a b g:(forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.findTable a n=SourceIndex.findTable b n)->
 CachedIndexedValues.runGroup mode a g=CachedIndexedValues.runGroup mode b g.
Proof.
 intros Read Table;apply group;[apply CachedViewKnot.core;assumption|exact Read].
Qed.
End CachedViewDeclarations.
Print Assumptions CachedViewDeclarations.run.
Print Assumptions CachedViewDeclarations.run_group.
