(** Rich quick equality, lambda telescopes and early-result fallback.
    The source compares domains before opening, propagates hereditary full
    certificate checks, and distinguishes Some false from an unknown result. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall CoreLiteralGuards CoreDefEq
 CachedOpenedComparison CachedLambdaInner CachedLambdaEquality CachedQuickEquality CachedQuickFallback
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticSyntax SourceDiagnosticEffects.
Import ListNotations BlockInstallation CoreLiteralGuards.
Unset Implicit Arguments.
Module SourceDiagnosticQuick.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module X:=SourceDiagnosticSyntax.
Module E:=SourceDiagnosticEffects.
Local Opaque CoreDefEq.lamsFuel.
Definition prefixI r d(next:Expr->Expr->S.CheckCM bool)A1 B1 A2 B2:S.CheckCM bool:=
  S.bind(C.defeq r d A1 A2)(fun ok=>if ok then
    S.bind(X.inst1 B1(EFVar d A2)0)(fun b1=>
    S.bind(X.inst1 B2(EFVar d A2)0)(fun b2=>next b1 b2))else S.ret false).
Definition innerI mode r d b1 b2:S.CheckCM bool:=
  S.bind(C.defeq r(S d)b1 b2)(fun ok=>if ok then if verifiedChecks mode then
    S.bind(C.infer r(S d)b1)(fun t1=>
    S.bind(C.infer r(S d)b2)(fun t2=>C.defeq r(S d)t1 t2))
    else S.ret true else S.ret false).
Fixpoint lamsI mode r fuel d A1 B1 A2 B2:S.CheckCM bool:=
  prefixI r d(fun b1 b2=>match fuel,b1,b2 with
    |S n,ELam A b,ELam A' b'=>if eqExpr b1 b2 then S.ret true else lamsI mode r n(S d)A b A' b'
    |_,_,_=>innerI mode r d b1 b2 end)A1 B1 A2 B2.
Definition levelI u v:=S.bind(E.level u v)(E.fueled UniverseMismatch).
Definition piI r d A1 B1 A2 B2:=prefixI r d
  (fun b1 b2=>C.defeq r(S d)b1 b2)A1 B1 A2 B2.
Definition quickI mode r d a b:S.CheckCM(option bool):=
  if eqExpr a b then S.ret(Some true)else match a,b with
  |ESort u,ESort v=>S.bind(levelI u v)(fun ok=>S.ret(Some ok))
  |ELit l1,ELit l2=>S.ret(Some(if literal_eq_dec l1 l2 then true else false))
  |EForall A1 B1,EForall A2 B2=>S.bind(piI r d A1 B1 A2 B2)(fun ok=>S.ret(Some ok))
  |ELam A1 B1,ELam A2 B2=>S.bind(lamsI mode r CoreDefEq.lamsFuel d A1 B1 A2 B2)(fun ok=>S.ret(Some ok))
  |_,_=>S.ret None end.
Definition runI mode r d a b(next:S.CheckCM bool):S.CheckCM bool:=S.bind(quickI mode r d a b)(fun q=>
  match q with Some v=>S.ret v|None=>next end).

Theorem prefix_refines r q d next old A1 B1 A2 B2:C.Related r q->
 (forall a b,S.Refines(next a b)(old a b))->S.Refines(prefixI r d next A1 B1 A2 B2)(CachedOpenedComparison.prefixI q d old A1 B1 A2 B2).
Proof.
 intros Same Next;unfold prefixI,CachedOpenedComparison.prefixI.
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[|apply S.ret_refines]].
 apply S.bind_refines;[apply X.inst1_refines|intro b1].
 apply S.bind_refines;[apply X.inst1_refines|intro;apply Next].
Qed.
Theorem inner_refines mode r q d b1 b2:C.Related r q->S.Refines(innerI mode r d b1 b2)(CachedLambdaInner.innerI mode q d b1 b2).
Proof.
 intro Same;unfold innerI,CachedLambdaInner.innerI;apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[|apply S.ret_refines]].
 destruct(verifiedChecks mode);[|apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro t1].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro;apply(C.related_defeq r q Same)].
Qed.
Theorem lams_refine mode r q fuel:C.Related r q->forall d A1 B1 A2 B2,
 S.Refines(lamsI mode r fuel d A1 B1 A2 B2)(CachedLambdaEquality.lamsI mode q fuel d A1 B1 A2 B2).
Proof.
 intro Same;induction fuel as[|fuel IH];intros;cbn[lamsI CachedLambdaEquality.lamsI];apply prefix_refines;try exact Same.
 - intros;apply inner_refines;exact Same.
 - intros a b;destruct a;try(apply inner_refines;exact Same);destruct b;try(apply inner_refines;exact Same).
   destruct(eqExpr(ELam a1 a2)(ELam b1 b2));[apply S.ret_refines|apply IH].
Qed.
Theorem level_refines u v:S.Refines(levelI u v)(CachedQuickEquality.levelI u v).
Proof. unfold levelI,CachedQuickEquality.levelI;apply S.bind_refines;[apply E.level_refines|intro;apply E.fueled_refines]. Qed.
Theorem pi_refines r q d A1 B1 A2 B2:C.Related r q->S.Refines(piI r d A1 B1 A2 B2)(CachedQuickEquality.piI q d A1 B1 A2 B2).
Proof. intro Same;unfold piI,CachedQuickEquality.piI;apply prefix_refines;[exact Same|intros;apply(C.related_defeq r q Same)]. Qed.
Theorem quick_refines mode r q d a b:C.Related r q->S.Refines(quickI mode r d a b)(CachedQuickEquality.quickI mode q d a b).
Proof.
 intro Same;unfold quickI,CachedQuickEquality.quickI;destruct(eqExpr a b);[apply S.ret_refines|].
 destruct a;destruct b;try apply S.ret_refines.
 all:apply S.bind_refines;[try apply level_refines;try(apply pi_refines;exact Same);try(apply lams_refine;exact Same)|intro;apply S.ret_refines].
Qed.
Theorem run_refines mode r q d a b next old:C.Related r q->S.Refines next old->S.Refines(runI mode r d a b next)(CachedQuickFallback.runI mode q d a b old).
Proof.
 intros Same Next;unfold runI,CachedQuickFallback.runI;apply S.bind_refines;[apply quick_refines;exact Same|intros[v|];[apply S.ret_refines|exact Next]].
Qed.
End SourceDiagnosticQuick.
Print Assumptions SourceDiagnosticQuick.lams_refine.
Print Assumptions SourceDiagnosticQuick.quick_refines.
Print Assumptions SourceDiagnosticQuick.run_refines.
