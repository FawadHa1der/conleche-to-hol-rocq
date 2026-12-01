(** Rich stuck-term dispatch and constant/application congruence. String
    support special cases, full eta and structural/proof alternatives follow
    the actual source order, without reconstructing erased error messages. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CachedIndexedInference CachedCongruence CachedStuckEquality
 SourcePromiseState SourcePromiseCore SourcePromiseEffects SourcePromiseIotaChecks SourcePromiseStructures SourcePromiseQueryProgram SourcePromiseGuardQueries SourcePromiseBranch SourceDiagnosticStuck.
Import ListNotations BlockInstallation CoreLiterals.
Unset Implicit Arguments.
Module SourcePromiseStuck.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module E:=SourcePromiseEffects.
Module I:=SourcePromiseIotaChecks.
Module F:=SourcePromiseStructures.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseGuardQueries.
Module B:=SourcePromiseBranch.
Definition stringGuard c:=G.andThen(Q.ret bool(Name_eqb c stringOfListName))G.strSupport.
Definition constantsI n us n' us':S.CheckCM bool:=if Name_eqb n n' then
 S.bind(E.levelList us us')(E.fueled UniverseMismatch)else S.ret false.
Definition appsI r d a b:S.CheckCM bool:=if length(getAppArgs a)=?length(getAppArgs b)then
  S.bind(C.defeq r d(getAppFn a)(getAppFn b))(fun ok=>if ok then
    I.defEqListI r d(getAppArgs a)(getAppArgs b)else S.ret false)else S.ret false.
Definition stuckI mode r d a b:S.CheckCM bool:=match a,b with
  |ELit(LitStr st),EApp(EConst cO[])x=>B.choose(stringGuard cO)
    (C.defeq r d(strLitToConstructor st)b)(F.stuckI r d a b)
  |EApp(EConst cO[])x,ELit(LitStr st)=>B.choose(stringGuard cO)
    (C.defeq r d a(strLitToConstructor st))(F.stuckI r d a b)
  |EFVar i _,EFVar j _=>if i=?j then S.ret true else F.stuckI r d a b
  |EConst n us,EConst n' us'=>F.orElseI(constantsI n us n' us')(F.stuckI r d a b)
  |EApp _ _,EApp _ _=>F.orElseI(appsI r d a b)(F.stuckI r d a b)
  |ELam ty body,_=>F.orElseI(F.lambdaEta mode r d ty body b)(F.stuckI r d a b)
  |_,ELam ty body=>F.orElseI(F.lambdaEta mode r d ty body a)(F.stuckI r d a b)
  |_,_=>F.stuckI r d a b end.

Theorem constants_refine fe n us n' us':S.Same fe(constantsI n us n' us')(SourceDiagnosticStuck.constantsI n us n' us').
Proof.
 unfold constantsI,SourceDiagnosticStuck.constantsI;destruct(Name_eqb n n');[|apply S.ret_same].
 apply S.bind_same;[apply E.levelList_same|intro;apply E.fueled_same].
Qed.
Theorem apps_refine fe r q d a b:C.Related fe r q->S.Same fe(appsI r d a b)(SourceDiagnosticStuck.appsI q d a b).
Proof.
 intro Same;unfold appsI,SourceDiagnosticStuck.appsI;destruct(length(getAppArgs a)=?length(getAppArgs b));[|apply S.ret_same].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[apply I.list_refines;exact Same|apply S.ret_same]].
Qed.
Theorem stuck_refines mode r q fe d a b:C.Related fe r q->S.Same fe(stuckI mode r d a b)(SourceDiagnosticStuck.stuckI mode q fe d a b).
Proof.
 intro Same;unfold stuckI,SourceDiagnosticStuck.stuckI;destruct a;destruct b.
 all:repeat first
 [solve[apply B.source;[unfold stringGuard;rewrite G.and_exact,G.str_exact;reflexivity|apply(C.related_defeq fe r q Same)|apply F.stuck_refines;exact Same]]
 |solve[apply F.stuck_refines;exact Same]
 |solve[apply S.ret_same]
 |solve[apply(C.related_defeq fe r q Same)]
 |solve[apply F.or_refines;[apply constants_refine|apply F.stuck_refines;exact Same]]
 |solve[apply F.or_refines;[apply apps_refine;exact Same|apply F.stuck_refines;exact Same]]
 |solve[apply F.or_refines;[apply F.lambda_refines;exact Same|apply F.stuck_refines;exact Same]]
 |match goal with |-S.Same _ (if ?x then _ else _) _=>destruct x end
 |match goal with |-S.Same _ (match ?x with _=>_ end) _=>destruct x end].
Qed.
End SourcePromiseStuck.
Print Assumptions SourcePromiseStuck.stuck_refines.
