(** Source proof-irrelevance, literal conversion and checked fabrication
    calls. The second proposition query executes even when the first
    level comparison returns false; trusted mode skips only its certificate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals MajorPreparation
 CachedIndexedInference CachedProofIrrelevance CachedMajorTypes CachedLiteralReduction CachedFabrication
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEffects.
Import ListNotations BlockInstallation CoreLiterals.
Unset Implicit Arguments.
Module SourceDiagnosticRescueCalls.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module E:=SourceDiagnosticEffects.
Definition typeSortI r d a:S.CheckCM Expr:=
  S.bind(C.inferIO r d a)(fun ta=>
  S.bind(C.inferIO r d ta)(fun tta=>C.whnf r d tta)).
Definition levelZeroI u:=S.bind(E.level u LZero)(E.fueled UniverseMismatch).
Definition proofIrrelI r d a b:S.CheckCM bool:=S.bind(typeSortI r d a)(fun sa=>match sa with
  |ESort u=>S.bind(levelZeroI u)(fun okA=>S.bind(typeSortI r d b)(fun sb=>match sb with
    |ESort v=>S.bind(levelZeroI v)(fun okB=>S.ret(okA&&okB))|_=>S.ret false end))
  |_=>S.ret false end).
Definition typeI r d major:S.CheckCM Expr:=S.bind(C.inferIO r d major)(fun tm=>C.whnf r d tm).
Definition litToCtorIfNatI fe e:S.CheckCM Expr:=S.ret(match e with
  |ELit(LitNat n)=>if CachedIndexedInference.natLitSupportedF fe then natLitToConstructor n else e|_=>e end).
Definition litMajorToCtorI r fe d e:S.CheckCM Expr:=match e with
  |ELit(LitStr str)=>if CachedIndexedInference.strLitSupportedF fe then
    C.whnf r d(strLitToConstructor str)else S.ret e
  |_=>litToCtorIfNatI fe e end.
Definition projLitToCtorI r fe d e:S.CheckCM Expr:=match e with
  |ELit(LitStr str)=>if CachedIndexedInference.strLitSupportedF fe then
    C.whnf r d(strLitToConstructor str)else S.ret e
  |_=>S.ret e end.
Definition certAtI mode(c:S.CheckCM bool):S.CheckCM bool:=if verifiedChecks mode then c else S.ret true.
Definition checkedFabricationI mode r d tmaj major fab:S.CheckCM Expr:=
  if MajorPreparation.scopeAllowed d fab major then
    S.bind(C.inferIO r d fab)(fun tfab=>
    S.bind(C.defeq r d tmaj tfab)(fun eq=>if eq then
      S.bind(certAtI mode(proofIrrelI r d fab major))(fun ok=>
        S.ret(if ok then fab else major))else S.ret major))
  else S.ret major.

Theorem sort_refines r q d a:C.Related r q->S.Refines(typeSortI r d a)(CachedProofIrrelevance.typeSortI q d a).
Proof.
 intro Same;unfold typeSortI,CachedProofIrrelevance.typeSortI.
 apply S.bind_refines;[apply(C.related_inferIO r q Same)|intro ta].
 apply S.bind_refines;[apply(C.related_inferIO r q Same)|intro;apply(C.related_whnf r q Same)].
Qed.
Theorem zero_refines u:S.Refines(levelZeroI u)(CachedProofIrrelevance.levelZeroI u).
Proof. unfold levelZeroI,CachedProofIrrelevance.levelZeroI;apply S.bind_refines;[apply E.level_refines|intro;apply E.fueled_refines]. Qed.
Theorem proof_refines r q d a b:C.Related r q->S.Refines(proofIrrelI r d a b)(CachedProofIrrelevance.proofIrrelI q d a b).
Proof.
 intro Same;unfold proofIrrelI,CachedProofIrrelevance.proofIrrelI.
 apply S.bind_refines;[apply sort_refines;exact Same|intro sa;destruct sa;try(apply S.ret_refines)].
 apply S.bind_refines;[apply zero_refines|intro okA].
 apply S.bind_refines;[apply sort_refines;exact Same|intro sb;destruct sb;try(apply S.ret_refines)].
 apply S.bind_refines;[apply zero_refines|intro;apply S.ret_refines].
Qed.
Theorem type_refines r q d a:C.Related r q->S.Refines(typeI r d a)(CachedMajorTypes.typeI q d a).
Proof.
 intro Same;unfold typeI,CachedMajorTypes.typeI;apply S.bind_refines;[apply(C.related_inferIO r q Same)|intro;apply(C.related_whnf r q Same)].
Qed.
Theorem nat_refines fe e:S.Refines(litToCtorIfNatI fe e)(CachedLiteralReduction.litToCtorIfNatI fe e).
Proof. intro s;reflexivity. Qed.
Theorem literal_refines r q fe d e:C.Related r q->S.Refines(litMajorToCtorI r fe d e)(CachedLiteralReduction.litMajorToCtorI q fe d e).
Proof.
 intro Same;destruct e;try apply nat_refines;destruct l;[apply nat_refines|].
 cbn[litMajorToCtorI CachedLiteralReduction.litMajorToCtorI];destruct(CachedIndexedInference.strLitSupportedF fe);[apply(C.related_whnf r q Same)|apply S.ret_refines].
Qed.
Theorem projection_refines r q fe d e:C.Related r q->S.Refines(projLitToCtorI r fe d e)(CachedLiteralReduction.projLitToCtorI q fe d e).
Proof.
 intro Same;destruct e;try apply S.ret_refines;destruct l;[apply S.ret_refines|].
 cbn[projLitToCtorI CachedLiteralReduction.projLitToCtorI];destruct(CachedIndexedInference.strLitSupportedF fe);[apply(C.related_whnf r q Same)|apply S.ret_refines].
Qed.
Theorem cert_refines mode x y:S.Refines x y->S.Refines(certAtI mode x)(CachedFabrication.certAtI mode y).
Proof. intro Same;unfold certAtI,CachedFabrication.certAtI;destruct(verifiedChecks mode);[exact Same|apply S.ret_refines]. Qed.
Theorem fabrication_refines mode r q d tmaj major fab:C.Related r q->
 S.Refines(checkedFabricationI mode r d tmaj major fab)(CachedFabrication.checkedFabricationI mode q d tmaj major fab).
Proof.
 intro Same;unfold checkedFabricationI,CachedFabrication.checkedFabricationI;destruct(MajorPreparation.scopeAllowed d fab major);[|apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_inferIO r q Same)|intro tfab].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[|apply S.ret_refines]].
 apply S.bind_refines;[apply cert_refines;apply proof_refines;exact Same|intro;apply S.ret_refines].
Qed.
End SourceDiagnosticRescueCalls.
Print Assumptions SourceDiagnosticRescueCalls.proof_refines.
Print Assumptions SourceDiagnosticRescueCalls.fabrication_refines.
