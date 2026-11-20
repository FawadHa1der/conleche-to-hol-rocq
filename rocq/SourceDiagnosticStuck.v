(** Rich stuck-term dispatch and constant/application congruence. String
    support special cases, full eta and structural/proof alternatives follow
    the actual source order, without reconstructing erased error messages. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CachedIndexedInference CachedCongruence CachedStuckEquality
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEffects SourceDiagnosticIotaChecks SourceDiagnosticStructures.
Import ListNotations BlockInstallation CoreLiterals.
Unset Implicit Arguments.
Module SourceDiagnosticStuck.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module E:=SourceDiagnosticEffects.
Module I:=SourceDiagnosticIotaChecks.
Module F:=SourceDiagnosticStructures.
Definition constantsI n us n' us':S.CheckCM bool:=if Name_eqb n n' then
 S.bind(E.levelList us us')(E.fueled UniverseMismatch)else S.ret false.
Definition appsI r d a b:S.CheckCM bool:=if length(getAppArgs a)=?length(getAppArgs b)then
  S.bind(C.defeq r d(getAppFn a)(getAppFn b))(fun ok=>if ok then
    I.defEqListI r d(getAppArgs a)(getAppArgs b)else S.ret false)else S.ret false.
Definition stuckI mode r fe d a b:S.CheckCM bool:=match a,b with
  |ELit(LitStr st),EApp(EConst cO[])x=>if Name_eqb cO stringOfListName&&CachedIndexedInference.strLitSupportedF fe then
    C.defeq r d(strLitToConstructor st)b else F.stuckI r fe d a b
  |EApp(EConst cO[])x,ELit(LitStr st)=>if Name_eqb cO stringOfListName&&CachedIndexedInference.strLitSupportedF fe then
    C.defeq r d a(strLitToConstructor st)else F.stuckI r fe d a b
  |EFVar i _,EFVar j _=>if i=?j then S.ret true else F.stuckI r fe d a b
  |EConst n us,EConst n' us'=>F.orElseI(constantsI n us n' us')(F.stuckI r fe d a b)
  |EApp _ _,EApp _ _=>F.orElseI(appsI r d a b)(F.stuckI r fe d a b)
  |ELam ty body,_=>F.orElseI(F.lambdaEta mode r d ty body b)(F.stuckI r fe d a b)
  |_,ELam ty body=>F.orElseI(F.lambdaEta mode r d ty body a)(F.stuckI r fe d a b)
  |_,_=>F.stuckI r fe d a b end.

Theorem constants_refine n us n' us':S.Refines(constantsI n us n' us')(CachedCongruence.constantsI n us n' us').
Proof.
 unfold constantsI,CachedCongruence.constantsI;destruct(Name_eqb n n');[|apply S.ret_refines].
 apply S.bind_refines;[apply E.list_refines|intro;apply E.fueled_refines].
Qed.
Theorem apps_refine r q d a b:C.Related r q->S.Refines(appsI r d a b)(CachedCongruence.appsI q d a b).
Proof.
 intro Same;unfold appsI,CachedCongruence.appsI;destruct(length(getAppArgs a)=?length(getAppArgs b));[|apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[apply I.list_refines;exact Same|apply S.ret_refines]].
Qed.
Theorem stuck_refines mode r q fe d a b:C.Related r q->S.Refines(stuckI mode r fe d a b)(CachedStuckEquality.stuckI mode q fe d a b).
Proof.
 intro Same;unfold stuckI,CachedStuckEquality.stuckI;destruct a;destruct b.
 all:repeat first
 [solve[apply F.stuck_refines;exact Same]
 |solve[apply S.ret_refines]
 |solve[apply(C.related_defeq r q Same)]
 |solve[apply F.or_refines;[apply constants_refine|apply F.stuck_refines;exact Same]]
 |solve[apply F.or_refines;[apply apps_refine;exact Same|apply F.stuck_refines;exact Same]]
 |solve[apply F.or_refines;[apply F.lambda_refines;exact Same|apply F.stuck_refines;exact Same]]
 |match goal with |-S.Refines(if ?x then _ else _) _=>destruct x end
 |match goal with |-S.Refines(match ?x with _=>_ end) _=>destruct x end].
Qed.
End SourceDiagnosticStuck.
Print Assumptions SourceDiagnosticStuck.stuck_refines.
