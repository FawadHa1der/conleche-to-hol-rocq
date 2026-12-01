(** Actual head reduction with deferred recursor/constructor/table reads.
    The arity precheck precedes major preparation and certificates; bulk
    beta peeling retains the exact cache and done/continue boundary. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution SpinalReduction CachedProjectionReduction CachedReductionSyntax
 SourceDiagnosticState SourceDiagnosticHeadReduction SourceDiagnosticMajor SourceDiagnosticFire
 SourcePromiseState SourcePromiseCore SourcePromiseEffects SourcePromiseRescueCalls SourcePromiseMajor SourcePromiseFire
 SourcePromiseReductionQueries SourcePromiseBranch.
Import ListNotations BlockInstallation IotaExecution SpinalReduction.
Unset Implicit Arguments.
Module SourcePromiseHeadReduction.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module E:=SourcePromiseEffects.
Module D:=SourceDiagnosticHeadReduction.
Module DS:=SourceDiagnosticState.
Module J:=SourcePromiseReductionQueries.
Module B:=SourcePromiseBranch.
Definition record mode r d e name levels found:S.CheckCM(option Expr):=match found with
 |Some(CIRec cv major recParams rules)=>let args:=getAppArgs e in
 if (length args=?major+1)&&(length levels=?length(cv_lparams cv))&&isSome(peelPis(major+1)(cv_type cv))then
 S.bind(SourcePromiseMajor.prepareMajorI mode r d name rules(nth major args(EBVar 0)))(fun prepared=>
 SourcePromiseFire.preparedI mode r d name cv major recParams rules levels args prepared)
 else S.ret None|_=>S.ret None end.
Definition sourceRecord mode r fe d e name levels found:DS.CheckCM(option Expr):=match found with
 |Some(CIRec cv major recParams rules)=>let args:=getAppArgs e in
 if (length args=?major+1)&&(length levels=?length(cv_lparams cv))&&isSome(peelPis(major+1)(cv_type cv))then
 DS.bind(SourceDiagnosticMajor.prepareMajorI mode r fe d name rules(nth major args(EBVar 0)))(fun prepared=>
 SourceDiagnosticFire.preparedI mode r fe d name cv major recParams rules levels args prepared)
 else DS.ret None|_=>DS.ret None end.
Definition iotaRecI mode r d e:S.CheckCM(option Expr):=match getAppFn e with
 |EConst name levels=>S.bind(S.constant name)(record mode r d e name levels)|_=>S.ret None end.
Definition reduceProjCoreI mode r d sn i subject:S.CheckCM(option Expr):=
 S.bind(SourcePromiseRescueCalls.projLitToCtorI r d subject)(fun converted=>S.reads(J.select mode sn i converted)).
Fixpoint betaPeelI t acc args{struct args}:S.CheckCM Step:=match args with
 |[]=>S.bind(E.bulk t acc 0)(fun e=>S.ret(Continue e))
 |a::rest=>match t with
 |ELam _ body=>betaPeelI body(a::acc)rest
 |_=>S.bind(E.bulk t acc 0)(fun e=>S.bind(SourcePromiseFire.apps e(a::rest))(fun result=>S.ret(Continue result)))end end.
Definition guardedIotaI mode r d e:=B.choose(J.arity e)(iotaRecI mode r d e)(S.ret None).
Definition advanceI mode r d v a rest(next:Expr->S.CheckCM Step):S.CheckCM Step:=
 S.bind(guardedIotaI mode r d(EApp v a))(fun red=>match red with Some e=>S.ret(Continue(mkAppN e rest))|None=>next(EApp v a)end).
Fixpoint whnfAppI mode r d v args{struct args}:S.CheckCM Step:=match args with
 |[]=>S.ret(Done v)|a::rest=>match v with
 |ELam _ body=>betaPeelI body[a]rest|_=>advanceI mode r d v a rest(fun e=>whnfAppI mode r d e rest)end end.
Theorem record_same fe mode r q d e name levels found:C.Related fe r q->
 S.Same fe(record mode r d e name levels found)(sourceRecord mode q fe d e name levels found).
Proof.
 intro Same;unfold record,sourceRecord;destruct found as[ci|];[destruct ci|];try apply S.ret_same.
 repeat match goal with|-S.Same _ (if ?test then _ else _)(if ?test then _ else _)=>destruct test end;try apply S.ret_same.
 apply S.bind_same;[apply SourcePromiseMajor.prepare_same;exact Same|intro;apply SourcePromiseFire.prepared_same;exact Same].
Qed.
Theorem iota_same fe mode r q d e:C.Related fe r q->S.Same fe(iotaRecI mode r d e)(D.iotaRecI mode q fe d e).
Proof.
 intro Same;unfold iotaRecI,D.iotaRecI;destruct(getAppFn e);try apply S.ret_same.
 change(S.Same fe(S.bind(S.constant n)(record mode r d e n l))(DS.bind(DS.ret(SourceIndex.find fe n))(sourceRecord mode q fe d e n l))).
 apply S.bind_same;[apply S.constant_same|intro;apply record_same;exact Same].
Qed.
Theorem projection_same fe mode r q d sn i subject:C.Related fe r q->
 S.Same fe(reduceProjCoreI mode r d sn i subject)(D.reduceProjCoreI mode q fe d sn i subject).
Proof.
 intro Same;unfold reduceProjCoreI,D.reduceProjCoreI;apply S.bind_same;[apply SourcePromiseRescueCalls.projection_refines;exact Same|intro converted].
 rewrite<-J.select_exact;apply S.reads_same.
Qed.
Theorem beta_same fe args:forall t acc,S.Same fe(betaPeelI t acc args)(D.betaPeelI t acc args).
Proof.
 induction args as[|a rest IH];intros t acc.
 - cbn[betaPeelI D.betaPeelI];apply S.bind_same;[apply E.bulk_same|intro;apply S.ret_same].
 - destruct t;try apply IH.
   all:cbn[betaPeelI D.betaPeelI];apply S.bind_same;[apply E.bulk_same|intro e].
   all:apply S.bind_same;[intro cache;reflexivity|intro;apply S.ret_same].
Qed.
Theorem guarded_same fe mode r q d e:C.Related fe r q->S.Same fe(guardedIotaI mode r d e)(D.guardedIotaI mode q fe d e).
Proof. intro Same;unfold guardedIotaI,D.guardedIotaI;apply B.source;[apply J.arity_exact|apply iota_same;exact Same|apply S.ret_same]. Qed.
Theorem advance_same fe mode r q d v a rest next old:C.Related fe r q->(forall e,S.Same fe(next e)(old e))->
 S.Same fe(advanceI mode r d v a rest next)(D.advanceI mode q fe d v a rest old).
Proof. intros Same Next;unfold advanceI,D.advanceI;apply S.bind_same;[apply guarded_same;exact Same|intros[e|];[apply S.ret_same|apply Next]]. Qed.
Theorem app_same fe mode r q d args:C.Related fe r q->forall v,S.Same fe(whnfAppI mode r d v args)(D.whnfAppI mode q fe d v args).
Proof.
 intro Same;induction args;intro v;[apply S.ret_same|].
 destruct v;try apply beta_same.
 all:cbn[whnfAppI D.whnfAppI];apply advance_same;[exact Same|exact IHargs].
Qed.
End SourcePromiseHeadReduction.
Print Assumptions SourcePromiseHeadReduction.app_same.
Print Assumptions SourcePromiseHeadReduction.iota_same.
