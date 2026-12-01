(** Lazy delta reads the two unfolding guards in source order, then
    reads both hints only when both heads unfold. Projection priority,
    equality shortcuts and stored-value probes retain the source order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax CoreDefEq CachedGuards SourceDiagnosticState SourceDiagnosticDelta SourceDiagnosticEqualityBasics
 SourcePromiseState SourcePromiseCore SourcePromiseUnfold SourcePromiseQuick SourcePromiseEqualityBasics SourcePromiseHeadQueries SourcePromiseReadBind.
Import ListNotations CoreDefEq.
Unset Implicit Arguments.
Module SourcePromiseDelta.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module Q:=SourcePromiseQuick.
Module B:=SourcePromiseEqualityBasics.
Module H:=SourcePromiseHeadQueries.
Module R:=SourcePromiseReadBind.
Module D:=SourceDiagnosticDelta.
Module DS:=SourceDiagnosticState.
Definition quickI mode r d a b:S.CheckCM DeltaStep:=S.bind(Q.quickI mode r d a b)(fun q=>
  S.ret(match q with Some true=>Eq|Some false=>Diff|None=>Cont a b end)).
Definition leftI mode r d a b:S.CheckCM DeltaStep:=S.bind(SourcePromiseUnfold.unfoldDefinition a)(fun o=>match o with
  |Some a2=>S.bind(C.whnfCore r true d a2)(fun a3=>quickI mode r d a3 b)|None=>S.ret Unknown end).
Definition rightI mode r d a b:S.CheckCM DeltaStep:=S.bind(SourcePromiseUnfold.unfoldDefinition b)(fun o=>match o with
  |Some b2=>S.bind(C.whnfCore r true d b2)(fun b3=>quickI mode r d a b3)|None=>S.ret Unknown end).
Definition bothI mode r d a b:S.CheckCM DeltaStep:=
  S.bind(SourcePromiseUnfold.unfoldDefinition a)(fun oa=>S.bind(SourcePromiseUnfold.unfoldDefinition b)(fun ob=>match oa,ob with
  |Some a2,Some b2=>S.bind(C.whnfCore r true d a2)(fun a3=>
    S.bind(C.whnfCore r true d b2)(fun b3=>quickI mode r d a3 b3))|_,_=>S.ret Unknown end)).
Definition hints mode r d a b ha hb:S.CheckCM DeltaStep:=
 if hintLt hb ha then leftI mode r d a b else
 if hintLt ha hb then rightI mode r d a b else
 S.bind(if sameRegular ha hb&&CachedGuards.sameConstHeadsC a b then B.defeqSpineI r d a b else S.ret false)(fun same=>
 if same then S.ret Eq else bothI mode r d a b).
Definition choice mode r d a b(canA canB:bool):S.CheckCM DeltaStep:=match canA,canB with
 |false,false=>S.ret Unknown
 |true,false=>S.bind(B.tryUnfoldProjAppI r d b)(fun o=>match o with Some b2=>quickI mode r d a b2|None=>leftI mode r d a b end)
 |false,true=>S.bind(B.tryUnfoldProjAppI r d a)(fun o=>match o with Some a2=>quickI mode r d a2 b|None=>rightI mode r d a b end)
 |true,true=>S.bind(S.reads(H.hint a))(fun ha=>S.bind(S.reads(H.hint b))(hints mode r d a b ha))end.
Definition stepI mode r d a b:=S.bind(S.reads(H.unfoldable a))(fun canA=>S.bind(S.reads(H.unfoldable b))(choice mode r d a b canA)).
Definition sourceHints mode q fe d a b ha hb:=
 if hintLt hb ha then D.leftI mode q fe d a b else
 if hintLt ha hb then D.rightI mode q fe d a b else
 DS.bind(if sameRegular ha hb&&CachedGuards.sameConstHeadsC a b then SourceDiagnosticEqualityBasics.defeqSpineI q d a b else DS.ret false)(fun same=>
 if same then DS.ret Eq else D.bothI mode q fe d a b).
Definition sourceChoice mode q fe d a b(canA canB:bool):DS.CheckCM DeltaStep:=match canA,canB with
 |false,false=>DS.ret Unknown
 |true,false=>DS.bind(SourceDiagnosticEqualityBasics.tryUnfoldProjAppI q d b)(fun o=>match o with Some b2=>D.quickI mode q d a b2|None=>D.leftI mode q fe d a b end)
 |false,true=>DS.bind(SourceDiagnosticEqualityBasics.tryUnfoldProjAppI q d a)(fun o=>match o with Some a2=>D.quickI mode q d a2 b|None=>D.rightI mode q fe d a b end)
 |true,true=>sourceHints mode q fe d a b(CachedGuards.headHintC fe a)(CachedGuards.headHintC fe b)end.
Theorem source_step mode q fe d a b:D.stepI mode q fe d a b=sourceChoice mode q fe d a b(CachedGuards.unfoldableHeadC fe a)(CachedGuards.unfoldableHeadC fe b).
Proof. reflexivity. Qed.
Theorem quick_refines fe mode r q d a b:C.Related fe r q->S.Same fe(quickI mode r d a b)(SourceDiagnosticDelta.quickI mode q d a b).
Proof. intro Same;unfold quickI,SourceDiagnosticDelta.quickI;apply S.bind_same;[apply Q.quick_refines;exact Same|intro;apply S.ret_same]. Qed.
Theorem left_refines fe mode r q d a b:C.Related fe r q->S.Same fe(leftI mode r d a b)(SourceDiagnosticDelta.leftI mode q fe d a b).
Proof.
 intro Same;unfold leftI,SourceDiagnosticDelta.leftI;apply S.bind_same;[apply SourcePromiseUnfold.same|intros[a2|];[|apply S.ret_same]].
 apply S.bind_same;[apply(C.related_whnfCore fe r q Same)|intro;apply quick_refines;exact Same].
Qed.
Theorem right_refines fe mode r q d a b:C.Related fe r q->S.Same fe(rightI mode r d a b)(SourceDiagnosticDelta.rightI mode q fe d a b).
Proof.
 intro Same;unfold rightI,SourceDiagnosticDelta.rightI;apply S.bind_same;[apply SourcePromiseUnfold.same|intros[b2|];[|apply S.ret_same]].
 apply S.bind_same;[apply(C.related_whnfCore fe r q Same)|intro;apply quick_refines;exact Same].
Qed.
Theorem both_refines fe mode r q d a b:C.Related fe r q->S.Same fe(bothI mode r d a b)(SourceDiagnosticDelta.bothI mode q fe d a b).
Proof.
 intro Same;unfold bothI,SourceDiagnosticDelta.bothI;apply S.bind_same;[apply SourcePromiseUnfold.same|intro oa].
 apply S.bind_same;[apply SourcePromiseUnfold.same|intro ob;destruct oa,ob;try apply S.ret_same].
 apply S.bind_same;[apply(C.related_whnfCore fe r q Same)|intro a3].
 apply S.bind_same;[apply(C.related_whnfCore fe r q Same)|intro;apply quick_refines;exact Same].
Qed.
Theorem hints_same fe mode r q d a b ha hb:C.Related fe r q->S.Same fe(hints mode r d a b ha hb)(sourceHints mode q fe d a b ha hb).
Proof.
 intro Same;unfold hints,sourceHints;destruct(hintLt hb ha);[apply left_refines;exact Same|].
 destruct(hintLt ha hb);[apply right_refines;exact Same|].
 apply S.bind_same;[destruct(sameRegular ha hb&&CachedGuards.sameConstHeadsC a b);[apply B.spine_refines;exact Same|apply S.ret_same]|].
 intros[];[apply S.ret_same|apply both_refines;exact Same].
Qed.
Theorem choice_same fe mode r q d a b canA canB:C.Related fe r q->S.Same fe(choice mode r d a b canA canB)(sourceChoice mode q fe d a b canA canB).
Proof.
 intro Same;destruct canA,canB;cbn[choice sourceChoice].
 - eapply(R.exact ReducibilityHint DeltaStep fe(H.hint a)(CachedGuards.headHintC fe a)
   _ (fun ha=>sourceHints mode q fe d a b ha(CachedGuards.headHintC fe b)));[apply H.hint_exact|intro ha].
   eapply(R.exact ReducibilityHint DeltaStep fe(H.hint b)(CachedGuards.headHintC fe b)
   _ (sourceHints mode q fe d a b ha));[apply H.hint_exact|intro hb;apply hints_same;exact Same].
 - apply S.bind_same;[apply B.projection_refines;exact Same|intros[b2|];[apply quick_refines|apply left_refines];exact Same].
 - apply S.bind_same;[apply B.projection_refines;exact Same|intros[a2|];[apply quick_refines|apply right_refines];exact Same].
 - apply S.ret_same.
Qed.
Theorem step_same fe mode r q d a b:C.Related fe r q->S.Same fe(stepI mode r d a b)(D.stepI mode q fe d a b).
Proof.
 intro Same;rewrite source_step;unfold stepI.
 eapply(R.exact bool DeltaStep fe(H.unfoldable a)(CachedGuards.unfoldableHeadC fe a)
 _ (fun canA=>sourceChoice mode q fe d a b canA(CachedGuards.unfoldableHeadC fe b)));[apply H.unfoldable_exact|intro canA].
 eapply(R.exact bool DeltaStep fe(H.unfoldable b)(CachedGuards.unfoldableHeadC fe b)
 _ (sourceChoice mode q fe d a b canA));[apply H.unfoldable_exact|intro canB;apply choice_same;exact Same].
Qed.
End SourcePromiseDelta.
Print Assumptions SourcePromiseDelta.step_same.
