(** Complete list and constructor-spine certificate operations with
    source diagnostics. False certificates remain ordinary booleans;
    recursive errors retain their payload and discard successor state. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax CachedIotaLists CachedIotaCertificates
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticIotaChecks.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module E:=SourceDiagnosticEffects.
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

Theorem list_refines r q d xs:C.Related r q->forall ys,S.Refines(defEqListI r d xs ys)(CachedIotaLists.defEqListI q d xs ys).
Proof.
 intro Same;induction xs;intros[|b ys];try(apply S.ret_refines).
 cbn[defEqListI CachedIotaLists.defEqListI];apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[apply IHxs|apply S.ret_refines]].
Qed.
Theorem pins_refine ps:forall lps us args t,S.Refines(pinArgsI lps us args t ps)(CachedIotaLists.pinArgsI lps us args t ps).
Proof.
 induction ps;intros;[apply S.ret_refines|].
 cbn[pinArgsI CachedIotaLists.pinArgsI];apply S.bind_refines;[apply E.levels_refines|intro pi].
 apply S.bind_refines;[apply E.spine_refines|intro v].
 apply S.bind_refines;[apply IHps|intro;apply S.ret_refines].
Qed.
Theorem index_refines r q d mI rP cnP ty args idx:C.Related r q->
 S.Refines(indexI r d mI rP cnP ty args idx)(CachedIotaLists.indexI q d mI rP cnP ty args idx).
Proof.
 intro Same;unfold indexI,CachedIotaLists.indexI;destruct(Nat.eqb mI rP);[apply S.ret_refines|].
 apply S.bind_refines;[apply E.residual_refines|intros[e|];[apply list_refines;exact Same|apply S.ret_refines]].
Qed.
Theorem step_refines r q d next old dom body acc arg:C.Related r q->
 (forall b vs,S.Refines(next b vs)(old b vs))->S.Refines(stepI r d next dom body acc arg)(CachedIotaCertificates.stepI q d old dom body acc arg).
Proof.
 intros Same Next;unfold stepI,CachedIotaCertificates.stepI.
 apply S.bind_refines;[apply E.bulk_refines|intro dom'].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro ta].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[apply Next|apply S.ret_refines]].
Qed.
Theorem certificates_refine r q d args:C.Related r q->forall ty acc,
 S.Refines(certificates r d ty acc args)(CachedIotaCertificates.certificates q d ty acc args).
Proof.
 intro Same;induction args as[|arg args IH];intros ty acc;[apply S.ret_refines|].
 destruct ty;try(apply S.ret_refines).
 - destruct acc as[|a acc];[apply S.ret_refines|].
   cbn[certificates CachedIotaCertificates.certificates];apply S.bind_refines;[apply E.bulk_refines|intro ty';destruct ty';try(apply S.ret_refines)].
   apply step_refines;[exact Same|exact IH].
 - cbn[certificates CachedIotaCertificates.certificates];apply step_refines;[exact Same|exact IH].
Qed.
Theorem full_refines r q d ty args:C.Related r q->S.Refines(fullI r d ty args)(CachedIotaCertificates.fullI q d ty args).
Proof. intro Same;apply certificates_refine;exact Same. Qed.
End SourceDiagnosticIotaChecks.
Print Assumptions SourceDiagnosticIotaChecks.index_refines.
Print Assumptions SourceDiagnosticIotaChecks.full_refines.
