(** Actual IotaChecks operations retain the diagnostic source control flow,
    full cached state and deferred recursive calls. Their slot relation
    remains a component obligation for the constructed query knot. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall CoreLiteralGuards CoreDefEq
 SourceDiagnosticIotaChecks SourcePromiseState SourcePromiseCore SourcePromiseSyntax SourcePromiseEffects.
Import ListNotations BlockInstallation CoreLiteralGuards.
Unset Implicit Arguments.
Module SourcePromiseIotaChecks.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module X:=SourcePromiseSyntax.
Module E:=SourcePromiseEffects.
Fixpoint defEqListI r d xs ys:S.CheckCM bool:=match xs,ys with
  |[],[]=>S.ret true|a::xs,b::ys=>S.bind(C.defeq r d a b)(fun ok=>
    if ok then defEqListI r d xs ys else S.ret false)|_,_=>S.ret false end.
Fixpoint pinArgsI lps us args t ps:S.CheckCM(list Expr):=match ps with
  |[]=>S.ret[]|p::ps=>S.bind(E.levels lps us p)(fun pi=>
    S.bind(E.spine args t pi)(fun v=>
    S.bind(pinArgsI lps us args t ps)(fun vs=>S.ret(v::vs))))end.
Definition indexI r d mI rP cnP ty args idx:S.CheckCM bool:=
  if Nat.eqb mI rP then S.ret true else S.bind(E.residual ty args)(fun residual=>
    match residual with Some e=>defEqListI r d(skipn cnP(getAppArgs e))idx|None=>S.ret false end).
Definition stepI r d(next:Expr->list Expr->S.CheckCM bool)dom body acc arg:S.CheckCM bool:=
  S.bind(E.bulk dom acc 0)(fun dom'=>
  S.bind(C.infer r d arg)(fun ta=>
  S.bind(C.defeq r d ta dom')(fun ok=>if ok then next body(arg::acc)else S.ret false))).
Fixpoint certificates r d ty acc args{struct args}:S.CheckCM bool:=match args with
  |[]=>S.ret true|arg::rest=>match ty with
    |EForall dom body=>stepI r d(fun b vs=>certificates r d b vs rest)dom body acc arg
    |EBVar _=>match acc with
      |[]=>S.ret false|_::_=>S.bind(E.bulk ty acc 0)(fun ty'=>match ty' with
        |EForall dom body=>stepI r d(fun b vs=>certificates r d b vs rest)dom body[]arg
        |_=>S.ret false end)end
    |_=>S.ret false end end.
Definition fullI r d ty args:=certificates r d ty[]args.

Theorem list_refines fe r q d xs:C.Related fe r q->forall ys,S.Same fe(defEqListI r d xs ys)(SourceDiagnosticIotaChecks.defEqListI q d xs ys).
Proof.
 intro Same;induction xs;intros[|b ys];try(apply S.ret_same).
 cbn[defEqListI SourceDiagnosticIotaChecks.defEqListI];apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[apply IHxs|apply S.ret_same]].
Qed.
Theorem pins_refine fe ps:forall lps us args t,S.Same fe(pinArgsI lps us args t ps)(SourceDiagnosticIotaChecks.pinArgsI lps us args t ps).
Proof.
 induction ps;intros;[apply S.ret_same|].
 cbn[pinArgsI SourceDiagnosticIotaChecks.pinArgsI];apply S.bind_same;[apply E.levels_same|intro pi].
 apply S.bind_same;[apply E.spine_same|intro v].
 apply S.bind_same;[apply IHps|intro;apply S.ret_same].
Qed.
Theorem index_refines fe r q d mI rP cnP ty args idx:C.Related fe r q->
 S.Same fe(indexI r d mI rP cnP ty args idx)(SourceDiagnosticIotaChecks.indexI q d mI rP cnP ty args idx).
Proof.
 intro Same;unfold indexI,SourceDiagnosticIotaChecks.indexI;destruct(Nat.eqb mI rP);[apply S.ret_same|].
 apply S.bind_same;[apply E.residual_same|intros[e|];[apply list_refines;exact Same|apply S.ret_same]].
Qed.
Theorem step_refines fe r q d next old dom body acc arg:C.Related fe r q->
 (forall b vs,S.Same fe(next b vs)(old b vs))->S.Same fe(stepI r d next dom body acc arg)(SourceDiagnosticIotaChecks.stepI q d old dom body acc arg).
Proof.
 intros Same Next;unfold stepI,SourceDiagnosticIotaChecks.stepI.
 apply S.bind_same;[apply E.bulk_same|intro dom'].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro ta].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[apply Next|apply S.ret_same]].
Qed.
Theorem certificates_refine fe r q d args:C.Related fe r q->forall ty acc,
 S.Same fe(certificates r d ty acc args)(SourceDiagnosticIotaChecks.certificates q d ty acc args).
Proof.
 intro Same;induction args as[|arg args IH];intros ty acc;[apply S.ret_same|].
 destruct ty;try(apply S.ret_same).
 - destruct acc as[|a acc];[apply S.ret_same|].
   cbn[certificates SourceDiagnosticIotaChecks.certificates];apply S.bind_same;[apply E.bulk_same|intro ty';destruct ty';try(apply S.ret_same)].
   apply step_refines;[exact Same|exact IH].
 - cbn[certificates SourceDiagnosticIotaChecks.certificates];apply step_refines;[exact Same|exact IH].
Qed.
Theorem full_refines fe r q d ty args:C.Related fe r q->S.Same fe(fullI r d ty args)(SourceDiagnosticIotaChecks.fullI q d ty args).
Proof. intro Same;apply certificates_refine;exact Same. Qed.
End SourcePromiseIotaChecks.
Print Assumptions SourcePromiseIotaChecks.index_refines.
Print Assumptions SourcePromiseIotaChecks.full_refines.
