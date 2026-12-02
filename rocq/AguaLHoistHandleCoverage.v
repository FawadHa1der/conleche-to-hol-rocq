(** Physical-key pruning covers every structural source reference, even
    when distinct handles denote the same expression. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLArenaExprMeaningExtension
 SourceUsedConstantsReferences SourceUsedConstantsSequence AguaLHoistHandleModel AguaLHoistHandleFacts
 AguaLHoistSourceView AguaLHoistHandleCoverageState.
Import ListNotations X64Words AguaLArenaExprGraph AguaLArenaExprMeaningExtension
 SourceUsedConstantsReferences SourceUsedConstantsSequence AguaLHoistHandleModel AguaLHoistHandleFacts
 AguaLHoistSourceView AguaLHoistHandleCoverageState.
Unset Implicit Arguments.
Module AguaLHoistHandleCoverage.
Theorem complete names levels lists graph:
 (forall seen accumulated key finalSeen finalNames,Run names graph seen accumulated key finalSeen finalNames->
  forall expression active,FrontExprMeaning names levels lists graph key expression->
  HandleAbove names levels lists graph expression active->HandleFinished names levels lists graph active seen accumulated->
  HandleFinished names levels lists graph active finalSeen finalNames/\Covered expression finalNames)/\
 (forall seen accumulated keys finalSeen finalNames,Runs names graph seen accumulated keys finalSeen finalNames->
  forall expressions active,Forall2(FrontExprMeaning names levels lists graph)keys expressions->
  Forall(fun expression=>HandleAbove names levels lists graph expression active)expressions->
  HandleFinished names levels lists graph active seen accumulated->
  HandleFinished names levels lists graph active finalSeen finalNames/\incl(referencesMany expressions)finalNames).
Proof.
 apply mutual_induction.
 - intros seen accumulated key Member expression active Meaning Above Ready;split;[exact Ready|].
   exact(hit_covered names levels lists graph key expression active seen accumulated Meaning Above Ready Member).
 - intros seen accumulated key node added finalSeen finalNames Missing View Direct Children IH expression active Meaning Above Ready.
   destruct(source_view names levels lists graph key expression Meaning)as[node'[added'[expressions[View'[Direct'[Meanings[References Smaller]]]]]]].
   rewrite View in View';injection View' as Node;subst node';rewrite Direct in Direct';injection Direct' as Added;subst added'.
   assert(ChildrenAbove:Forall(fun child=>HandleAbove names levels lists graph child(key::active))expressions).
   { apply Forall_forall;intros child Member;apply(above_child names levels lists graph key expression child active Meaning);[|exact Above].
     rewrite Forall_forall in Smaller;exact(Smaller child Member). }
   assert(Before:HandleFinished names levels lists graph(key::active)(key::seen)(accumulated++added)).
   { apply(AguaLHoistHandleCoverageState.finished_mono names levels lists graph _ _ accumulated).
     - intros name Member;apply in_or_app;left;exact Member.
     - apply AguaLHoistHandleCoverageState.mark;exact Ready. }
   destruct(IH expressions(key::active)Meanings ChildrenAbove Before)as[Done ChildrenCovered].
   pose proof(proj2(monotone names graph)(key::seen)(accumulated++added)(children node)finalSeen finalNames Children)as[Seen Grow].
   assert(Cover:Covered expression finalNames).
   { unfold Covered;rewrite References;intros name Member;apply in_app_or in Member;destruct Member as[Here|Child].
     - apply Grow,in_or_app;right;exact Here.
     - apply ChildrenCovered;exact Child. }
   split;[exact(finish_parent names levels lists graph key expression active finalSeen finalNames Meaning Done Cover)|exact Cover].
 - intros seen accumulated expressions active Meanings Above Ready;inversion Meanings;subst;split;[exact Ready|intros name Member;contradiction].
 - intros seen accumulated key rest middleSeen middleNames finalSeen finalNames First IHFirst Rest IHRest expressions active Meanings Above Ready.
   inversion Meanings as[|key' expression keys' tail KeyMeaning TailMeaning];subst.
   inversion Above as[|expression' tail' KeyAbove TailAbove];subst.
   destruct(IHFirst expression active KeyMeaning KeyAbove Ready)as[Middle KeyCovered].
   destruct(IHRest tail active TailMeaning TailAbove Middle)as[Final TailCovered].
   pose proof(proj2(monotone names graph)middleSeen middleNames rest finalSeen finalNames Rest)as[Seen Grow].
   split;[exact Final|intros name Member;change(In name(references expression++referencesMany tail))in Member].
   apply in_app_or in Member;destruct Member as[FirstReference|LaterReference];[apply Grow,KeyCovered;exact FirstReference|apply TailCovered;exact LaterReference].
Qed.
Theorem from_empty names levels lists graph key expression finalSeen finalNames:
 FrontExprMeaning names levels lists graph key expression->Run names graph[][]key finalSeen finalNames->Covered expression finalNames.
Proof.
 intros Meaning Run;apply(proj2(proj1(complete names levels lists graph)[][]key finalSeen finalNames Run expression[]Meaning
 ltac:(intros old value Member;contradiction)ltac:(intros old value Member;contradiction))).
Qed.
End AguaLHoistHandleCoverage.
Print Assumptions AguaLHoistHandleCoverage.from_empty.
