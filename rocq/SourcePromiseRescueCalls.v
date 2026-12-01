(** Exact proof-irrelevance and checked fabrication sequencing with
    deferred literal guards. The second proposition query still executes
    when the first level comparison is false, as in the actual source. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals MajorPreparation CachedIndexedInference
 SourceDiagnosticState SourceDiagnosticRescueCalls SourcePromiseState SourcePromiseCore SourcePromiseEffects SourcePromiseGuardQueries SourcePromiseBranch.
Import ListNotations BlockInstallation CoreLiterals.
Unset Implicit Arguments.
Module SourcePromiseRescueCalls.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module E:=SourcePromiseEffects.
Module G:=SourcePromiseGuardQueries.
Module B:=SourcePromiseBranch.
Definition typeSortI r d a:S.CheckCM Expr:=
  S.bind(C.inferIO r d a)(fun ta=>
  S.bind(C.inferIO r d ta)(fun tta=>C.whnf r d tta)).
Definition levelZeroI u:=S.bind(E.level u LZero)(E.fueled UniverseMismatch).
Definition proofIrrelI r d a b:S.CheckCM bool:=S.bind(typeSortI r d a)(fun sa=>match sa with
  |ESort u=>S.bind(levelZeroI u)(fun okA=>S.bind(typeSortI r d b)(fun sb=>match sb with
    |ESort v=>S.bind(levelZeroI v)(fun okB=>S.ret(okA&&okB))|_=>S.ret false end))
  |_=>S.ret false end).
Definition typeI r d major:S.CheckCM Expr:=S.bind(C.inferIO r d major)(fun tm=>C.whnf r d tm).
Definition litToCtorIfNatI e:S.CheckCM Expr:=match e with
 |ELit(LitNat n)=>B.choose G.natSupport(S.ret(natLitToConstructor n))(S.ret e)|_=>S.ret e end.
Definition litMajorToCtorI r d e:S.CheckCM Expr:=match e with
 |ELit(LitStr str)=>B.choose G.strSupport(C.whnf r d(strLitToConstructor str))(S.ret e)
 |_=>litToCtorIfNatI e end.
Definition projLitToCtorI r d e:S.CheckCM Expr:=match e with
 |ELit(LitStr str)=>B.choose G.strSupport(C.whnf r d(strLitToConstructor str))(S.ret e)
 |_=>S.ret e end.
Definition certAtI mode(c:S.CheckCM bool):S.CheckCM bool:=if verifiedChecks mode then c else S.ret true.
Definition checkedFabricationI mode r d tmaj major fab:S.CheckCM Expr:=
  if MajorPreparation.scopeAllowed d fab major then
    S.bind(C.inferIO r d fab)(fun tfab=>
    S.bind(C.defeq r d tmaj tfab)(fun eq=>if eq then
      S.bind(certAtI mode(proofIrrelI r d fab major))(fun ok=>
        S.ret(if ok then fab else major))else S.ret major))
  else S.ret major.

Theorem sort_refines fe r q d a:C.Related fe r q->S.Same fe(typeSortI r d a)(SourceDiagnosticRescueCalls.typeSortI q d a).
Proof.
 intro Same;unfold typeSortI,SourceDiagnosticRescueCalls.typeSortI.
 apply S.bind_same;[apply(C.related_inferIO fe r q Same)|intro ta].
 apply S.bind_same;[apply(C.related_inferIO fe r q Same)|intro;apply(C.related_whnf fe r q Same)].
Qed.
Theorem zero_refines fe u:S.Same fe(levelZeroI u)(SourceDiagnosticRescueCalls.levelZeroI u).
Proof. unfold levelZeroI,SourceDiagnosticRescueCalls.levelZeroI;apply S.bind_same;[apply E.level_same|intro;apply E.fueled_same]. Qed.
Theorem proof_refines fe r q d a b:C.Related fe r q->S.Same fe(proofIrrelI r d a b)(SourceDiagnosticRescueCalls.proofIrrelI q d a b).
Proof.
 intro Same;unfold proofIrrelI,SourceDiagnosticRescueCalls.proofIrrelI.
 apply S.bind_same;[apply sort_refines;exact Same|intro sa;destruct sa;try(apply S.ret_same)].
 apply S.bind_same;[apply zero_refines|intro okA].
 apply S.bind_same;[apply sort_refines;exact Same|intro sb;destruct sb;try(apply S.ret_same)].
 apply S.bind_same;[apply zero_refines|intro;apply S.ret_same].
Qed.
Theorem type_refines fe r q d a:C.Related fe r q->S.Same fe(typeI r d a)(SourceDiagnosticRescueCalls.typeI q d a).
Proof.
 intro Same;unfold typeI,SourceDiagnosticRescueCalls.typeI;apply S.bind_same;[apply(C.related_inferIO fe r q Same)|intro;apply(C.related_whnf fe r q Same)].
Qed.
Theorem nat_refines fe e:S.Same fe(litToCtorIfNatI e)(SourceDiagnosticRescueCalls.litToCtorIfNatI fe e).
Proof.
 destruct e;try apply S.ret_same;destruct l;[|apply S.ret_same].
 cbn[litToCtorIfNatI].
 pose proof(B.source Expr fe G.natSupport(CachedIndexedInference.natLitSupportedF fe)
 (S.ret(natLitToConstructor n))(S.ret(ELit(LitNat n)))
 (SourceDiagnosticState.ret(natLitToConstructor n))(SourceDiagnosticState.ret(ELit(LitNat n)))
 (G.nat_exact fe)(S.ret_same Expr fe(natLitToConstructor n))(S.ret_same Expr fe(ELit(LitNat n))))as Native.
 intro cache;rewrite Native;unfold SourceDiagnosticRescueCalls.litToCtorIfNatI.
 destruct(CachedIndexedInference.natLitSupportedF fe);reflexivity.
Qed.
Theorem literal_refines fe r q d e:C.Related fe r q->S.Same fe(litMajorToCtorI r d e)(SourceDiagnosticRescueCalls.litMajorToCtorI q fe d e).
Proof.
 intro Same;destruct e;try apply nat_refines;destruct l;[apply nat_refines|].
 cbn[litMajorToCtorI SourceDiagnosticRescueCalls.litMajorToCtorI];apply B.source;[apply G.str_exact|apply(C.related_whnf fe r q Same)|apply S.ret_same].
Qed.
Theorem projection_refines fe r q d e:C.Related fe r q->S.Same fe(projLitToCtorI r d e)(SourceDiagnosticRescueCalls.projLitToCtorI q fe d e).
Proof.
 intro Same;destruct e;try apply S.ret_same;destruct l;[apply S.ret_same|].
 cbn[projLitToCtorI SourceDiagnosticRescueCalls.projLitToCtorI];apply B.source;[apply G.str_exact|apply(C.related_whnf fe r q Same)|apply S.ret_same].
Qed.
Theorem cert_refines fe mode x y:S.Same fe x y->S.Same fe(certAtI mode x)(SourceDiagnosticRescueCalls.certAtI mode y).
Proof. intro Same;unfold certAtI,SourceDiagnosticRescueCalls.certAtI;destruct(verifiedChecks mode);[exact Same|apply S.ret_same]. Qed.
Theorem fabrication_refines fe mode r q d tmaj major fab:C.Related fe r q->
 S.Same fe(checkedFabricationI mode r d tmaj major fab)(SourceDiagnosticRescueCalls.checkedFabricationI mode q d tmaj major fab).
Proof.
 intro Same;unfold checkedFabricationI,SourceDiagnosticRescueCalls.checkedFabricationI;destruct(MajorPreparation.scopeAllowed d fab major);[|apply S.ret_same].
 apply S.bind_same;[apply(C.related_inferIO fe r q Same)|intro tfab].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[|apply S.ret_same]].
 apply S.bind_same;[apply cert_refines;apply proof_refines;exact Same|intro;apply S.ret_same].
Qed.
End SourcePromiseRescueCalls.
Print Assumptions SourcePromiseRescueCalls.proof_refines.
Print Assumptions SourcePromiseRescueCalls.fabrication_refines.
