(** Full rich lazy-delta step: source reducibility hints, projection
    priority and ordered stored-value probes are retained exactly. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax CoreDefEq CachedGuards CachedDeltaBranches CachedDeltaStep
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticUnfold SourceDiagnosticQuick SourceDiagnosticEqualityBasics.
Import ListNotations CoreDefEq.
Unset Implicit Arguments.
Module SourceDiagnosticDelta.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module Q:=SourceDiagnosticQuick.
Module B:=SourceDiagnosticEqualityBasics.
Definition quickI mode r d a b:S.CheckCM DeltaStep:=S.bind(Q.quickI mode r d a b)(fun q=>
  S.ret(match q with Some true=>Eq|Some false=>Diff|None=>Cont a b end)).
Definition leftI mode r fe d a b:S.CheckCM DeltaStep:=S.bind(SourceDiagnosticUnfold.unfoldDefinition fe a)(fun o=>match o with
  |Some a2=>S.bind(C.whnfCore r true d a2)(fun a3=>quickI mode r d a3 b)|None=>S.ret Unknown end).
Definition rightI mode r fe d a b:S.CheckCM DeltaStep:=S.bind(SourceDiagnosticUnfold.unfoldDefinition fe b)(fun o=>match o with
  |Some b2=>S.bind(C.whnfCore r true d b2)(fun b3=>quickI mode r d a b3)|None=>S.ret Unknown end).
Definition bothI mode r fe d a b:S.CheckCM DeltaStep:=
  S.bind(SourceDiagnosticUnfold.unfoldDefinition fe a)(fun oa=>S.bind(SourceDiagnosticUnfold.unfoldDefinition fe b)(fun ob=>match oa,ob with
  |Some a2,Some b2=>S.bind(C.whnfCore r true d a2)(fun a3=>
    S.bind(C.whnfCore r true d b2)(fun b3=>quickI mode r d a3 b3))|_,_=>S.ret Unknown end)).
Definition stepI mode r fe d a b:S.CheckCM DeltaStep:=
  match CachedGuards.unfoldableHeadC fe a,CachedGuards.unfoldableHeadC fe b with
  |false,false=>S.ret Unknown
  |true,false=>S.bind(B.tryUnfoldProjAppI r d b)(fun o=>match o with
    |Some b2=>quickI mode r d a b2|None=>leftI mode r fe d a b end)
  |false,true=>S.bind(B.tryUnfoldProjAppI r d a)(fun o=>match o with
    |Some a2=>quickI mode r d a2 b|None=>rightI mode r fe d a b end)
  |true,true=>let ha:=CachedGuards.headHintC fe a in let hb:=CachedGuards.headHintC fe b in
    if hintLt hb ha then leftI mode r fe d a b else
    if hintLt ha hb then rightI mode r fe d a b else
    S.bind(if sameRegular ha hb&&CachedGuards.sameConstHeadsC a b then B.defeqSpineI r d a b else S.ret false)(fun same=>
      if same then S.ret Eq else bothI mode r fe d a b)end.

Theorem quick_refines mode r q d a b:C.Related r q->S.Refines(quickI mode r d a b)(CachedDeltaBranches.quickI mode q d a b).
Proof. intro Same;unfold quickI,CachedDeltaBranches.quickI;apply S.bind_refines;[apply Q.quick_refines;exact Same|intro;apply S.ret_refines]. Qed.
Theorem left_refines mode r q fe d a b:C.Related r q->S.Refines(leftI mode r fe d a b)(CachedDeltaBranches.leftI mode q fe d a b).
Proof.
 intro Same;unfold leftI,CachedDeltaBranches.leftI;apply S.bind_refines;[apply SourceDiagnosticUnfold.refines|intros[a2|];[|apply S.ret_refines]].
 apply S.bind_refines;[apply(C.related_whnfCore r q Same)|intro;apply quick_refines;exact Same].
Qed.
Theorem right_refines mode r q fe d a b:C.Related r q->S.Refines(rightI mode r fe d a b)(CachedDeltaBranches.rightI mode q fe d a b).
Proof.
 intro Same;unfold rightI,CachedDeltaBranches.rightI;apply S.bind_refines;[apply SourceDiagnosticUnfold.refines|intros[b2|];[|apply S.ret_refines]].
 apply S.bind_refines;[apply(C.related_whnfCore r q Same)|intro;apply quick_refines;exact Same].
Qed.
Theorem both_refines mode r q fe d a b:C.Related r q->S.Refines(bothI mode r fe d a b)(CachedDeltaBranches.bothI mode q fe d a b).
Proof.
 intro Same;unfold bothI,CachedDeltaBranches.bothI;apply S.bind_refines;[apply SourceDiagnosticUnfold.refines|intro oa].
 apply S.bind_refines;[apply SourceDiagnosticUnfold.refines|intro ob;destruct oa,ob;try apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_whnfCore r q Same)|intro a3].
 apply S.bind_refines;[apply(C.related_whnfCore r q Same)|intro;apply quick_refines;exact Same].
Qed.
Theorem step_refines mode r q fe d a b:C.Related r q->S.Refines(stepI mode r fe d a b)(CachedDeltaStep.stepI mode q fe d a b).
Proof.
 intro Same;unfold stepI,CachedDeltaStep.stepI;destruct(CachedGuards.unfoldableHeadC fe a), (CachedGuards.unfoldableHeadC fe b).
 - destruct(hintLt(CachedGuards.headHintC fe b)(CachedGuards.headHintC fe a));[apply left_refines;exact Same|].
   destruct(hintLt(CachedGuards.headHintC fe a)(CachedGuards.headHintC fe b));[apply right_refines;exact Same|].
   apply S.bind_refines.
   + destruct(sameRegular(CachedGuards.headHintC fe a)(CachedGuards.headHintC fe b)&&CachedGuards.sameConstHeadsC a b);[apply B.spine_refines;exact Same|apply S.ret_refines].
   + intros[];[apply S.ret_refines|apply both_refines;exact Same].
 - apply S.bind_refines;[apply B.projection_refines;exact Same|intros[b2|];[apply quick_refines|apply left_refines];exact Same].
 - apply S.bind_refines;[apply B.projection_refines;exact Same|intros[a2|];[apply quick_refines|apply right_refines];exact Same].
 - apply S.ret_refines.
Qed.
End SourceDiagnosticDelta.
Print Assumptions SourceDiagnosticDelta.step_refines.
