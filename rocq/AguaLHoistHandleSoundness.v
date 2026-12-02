(** The physical-key traversal introduces no references and therefore has
    exactly the source structural dependency set from an empty visited set. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLArenaExprMeaningExtension
 SourceUsedConstants SourceUsedConstantsReferences SourceUsedConstantsSoundness SourceUsedConstantsSequence
 AguaLHoistHandleModel AguaLHoistSourceView AguaLHoistHandleCoverage.
Import ListNotations X64Words AguaLArenaExprGraph AguaLArenaExprMeaningExtension
 SourceUsedConstantsReferences SourceUsedConstantsSequence AguaLHoistHandleModel AguaLHoistSourceView.
Unset Implicit Arguments.
Module AguaLHoistHandleSoundness.
Theorem sound names levels lists graph:
 (forall seen accumulated key finalSeen finalNames,Run names graph seen accumulated key finalSeen finalNames->
  forall expression,FrontExprMeaning names levels lists graph key expression->
  forall name,In name finalNames->In name accumulated\/In name(references expression))/\
 (forall seen accumulated keys finalSeen finalNames,Runs names graph seen accumulated keys finalSeen finalNames->
  forall expressions,Forall2(FrontExprMeaning names levels lists graph)keys expressions->
  forall name,In name finalNames->In name accumulated\/In name(referencesMany expressions)).
Proof.
 apply mutual_induction.
 - intros seen accumulated key Seen expression Meaning name Member;left;exact Member.
 - intros seen accumulated key node added finalSeen finalNames Missing View Direct Children IH expression Meaning name Member.
   destruct(source_view names levels lists graph key expression Meaning)as[node'[added'[expressions[View'[Direct'[Meanings[References Smaller]]]]]]].
   rewrite View in View';injection View' as Node;subst node';rewrite Direct in Direct';injection Direct' as Added;subst added'.
   destruct(IH expressions Meanings name Member)as[Current|Child].
   + apply in_app_or in Current;destruct Current as[Original|Here];[left;exact Original|right;rewrite References;apply in_or_app;left;exact Here].
   + right;rewrite References;apply in_or_app;right;exact Child.
 - intros seen accumulated expressions Meanings name Member;left;exact Member.
 - intros seen accumulated key rest middleSeen middleNames finalSeen finalNames First IHFirst Rest IHRest expressions Meanings name Member.
   inversion Meanings as[|key' expression keys' tail KeyMeaning TailMeaning];subst.
   destruct(IHRest tail TailMeaning name Member)as[Current|Later].
   + destruct(IHFirst expression KeyMeaning name Current)as[Original|Here];[left;exact Original|right;apply in_or_app;left;exact Here].
   + right;apply in_or_app;right;exact Later.
Qed.
Theorem reference_membership names levels lists graph key expression finalSeen finalNames:
 FrontExprMeaning names levels lists graph key expression->Run names graph[][]key finalSeen finalNames->
 forall name,In name finalNames<->In name(references expression).
Proof.
 intros Meaning Run name;split.
 - intro Member;destruct(proj1(sound names levels lists graph)[][]key finalSeen finalNames Run expression Meaning name Member)as[Impossible|Reference];[contradiction|exact Reference].
 - exact(AguaLHoistHandleCoverage.from_empty names levels lists graph key expression finalSeen finalNames Meaning Run name).
Qed.
Theorem source_membership names levels lists graph key expression finalSeen finalNames:
 FrontExprMeaning names levels lists graph key expression->Run names graph[][]key finalSeen finalNames->
 forall name,In name finalNames<->In name(snd(SourceUsedConstants.go[][]expression)).
Proof.
 intros Meaning Run name;rewrite SourceUsedConstantsSoundness.exact_membership;apply(reference_membership _ _ _ _ _ _ _ _ Meaning Run).
Qed.
End AguaLHoistHandleSoundness.
Print Assumptions AguaLHoistHandleSoundness.source_membership.
