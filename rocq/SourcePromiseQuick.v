(** Actual Quick operations retain the diagnostic source control flow,
    full cached state and deferred recursive calls. Their slot relation
    remains a component obligation for the constructed query knot. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall CoreLiteralGuards CoreDefEq
 SourceDiagnosticQuick SourcePromiseState SourcePromiseCore SourcePromiseSyntax SourcePromiseEffects.
Import ListNotations BlockInstallation CoreLiteralGuards.
Unset Implicit Arguments.
Module SourcePromiseQuick.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module X:=SourcePromiseSyntax.
Module E:=SourcePromiseEffects.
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

Theorem prefix_refines fe r q d next old A1 B1 A2 B2:C.Related fe r q->
 (forall a b,S.Same fe(next a b)(old a b))->S.Same fe(prefixI r d next A1 B1 A2 B2)(SourceDiagnosticQuick.prefixI q d old A1 B1 A2 B2).
Proof.
 intros Same Next;unfold prefixI,SourceDiagnosticQuick.prefixI.
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[|apply S.ret_same]].
 apply S.bind_same;[apply X.inst1_same|intro b1].
 apply S.bind_same;[apply X.inst1_same|intro;apply Next].
Qed.
Theorem inner_refines fe mode r q d b1 b2:C.Related fe r q->S.Same fe(innerI mode r d b1 b2)(SourceDiagnosticQuick.innerI mode q d b1 b2).
Proof.
 intro Same;unfold innerI,SourceDiagnosticQuick.innerI;apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[|apply S.ret_same]].
 destruct(verifiedChecks mode);[|apply S.ret_same].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro t1].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro;apply(C.related_defeq fe r q Same)].
Qed.
Theorem lams_refine fe mode r q fuel:C.Related fe r q->forall d A1 B1 A2 B2,
 S.Same fe(lamsI mode r fuel d A1 B1 A2 B2)(SourceDiagnosticQuick.lamsI mode q fuel d A1 B1 A2 B2).
Proof.
 intro Same;induction fuel as[|fuel IH];intros;cbn[lamsI SourceDiagnosticQuick.lamsI];apply prefix_refines;try exact Same.
 - intros;apply inner_refines;exact Same.
 - intros a b;destruct a;try(apply inner_refines;exact Same);destruct b;try(apply inner_refines;exact Same).
   destruct(eqExpr(ELam a1 a2)(ELam b1 b2));[apply S.ret_same|apply IH].
Qed.
Theorem level_refines fe u v:S.Same fe(levelI u v)(SourceDiagnosticQuick.levelI u v).
Proof. unfold levelI,SourceDiagnosticQuick.levelI;apply S.bind_same;[apply E.level_same|intro;apply E.fueled_same]. Qed.
Theorem pi_refines fe r q d A1 B1 A2 B2:C.Related fe r q->S.Same fe(piI r d A1 B1 A2 B2)(SourceDiagnosticQuick.piI q d A1 B1 A2 B2).
Proof. intro Same;unfold piI,SourceDiagnosticQuick.piI;apply prefix_refines;[exact Same|intros;apply(C.related_defeq fe r q Same)]. Qed.
Theorem quick_refines fe mode r q d a b:C.Related fe r q->S.Same fe(quickI mode r d a b)(SourceDiagnosticQuick.quickI mode q d a b).
Proof.
 intro Same;unfold quickI,SourceDiagnosticQuick.quickI;destruct(eqExpr a b);[apply S.ret_same|].
 destruct a;destruct b;try apply S.ret_same.
 all:apply S.bind_same;[try apply level_refines;try(apply pi_refines;exact Same);try(apply lams_refine;exact Same)|intro;apply S.ret_same].
Qed.
Theorem run_refines fe mode r q d a b next old:C.Related fe r q->S.Same fe next old->S.Same fe(runI mode r d a b next)(SourceDiagnosticQuick.runI mode q d a b old).
Proof.
 intros Same Next;unfold runI,SourceDiagnosticQuick.runI;apply S.bind_same;[apply quick_refines;exact Same|intros[v|];[apply S.ret_same|exact Next]].
Qed.
End SourcePromiseQuick.
Print Assumptions SourcePromiseQuick.lams_refine.
Print Assumptions SourcePromiseQuick.quick_refines.
Print Assumptions SourcePromiseQuick.run_refines.
