(** Actual iota/projection and bulk beta paths for rich head reduction.
    The arity precheck, whole-spine order, major preparation and exact
    done/continue boundary all retain source cache/error behavior. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution SpinalReduction
 CachedIotaReduction CachedProjectionReduction CachedReductionSyntax CachedSpinalReduction
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEffects SourceDiagnosticRescueCalls
 SourceDiagnosticMajor SourceDiagnosticFire.
Import ListNotations BlockInstallation IotaExecution SpinalReduction.
Unset Implicit Arguments.
Module SourceDiagnosticHeadReduction.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module E:=SourceDiagnosticEffects.
Definition iotaRecI mode r fe d e:S.CheckCM(option Expr):=match getAppFn e with
  |EConst c us=>match SourceIndex.find fe c with
    |Some(CIRec cv mI rP rules)=>let args:=getAppArgs e in
      if (length args=?mI+1)&&(length us=?length(cv_lparams cv))&&isSome(peelPis(mI+1)(cv_type cv))then
        S.bind(SourceDiagnosticMajor.prepareMajorI mode r fe d c rules(nth mI args(EBVar 0)))(fun major=>
          SourceDiagnosticFire.preparedI mode r fe d c cv mI rP rules us args major)
      else S.ret None|_=>S.ret None end|_=>S.ret None end.
Definition reduceProjCoreI mode r fe d sn i c:S.CheckCM(option Expr):=
  S.bind(SourceDiagnosticRescueCalls.projLitToCtorI r fe d c)(fun c'=>S.ret(CachedProjectionReduction.select mode fe sn i c')).
Fixpoint betaPeelI t acc args{struct args}:S.CheckCM Step:=match args with
  |[]=>S.bind(E.bulk t acc 0)(fun e=>S.ret(Continue e))
  |a::rest=>match t with
    |ELam _ body=>betaPeelI body(a::acc)rest
    |_=>S.bind(E.bulk t acc 0)(fun e=>
      S.bind(SourceDiagnosticFire.apps e(a::rest))(fun result=>S.ret(Continue result)))end end.
Definition guardedIotaI mode r fe d e:S.CheckCM(option Expr):=
  if CachedReductionSyntax.iotaArityOk fe e then iotaRecI mode r fe d e else S.ret None.
Definition advanceI mode r fe d v a rest(next:Expr->S.CheckCM Step):S.CheckCM Step:=
  S.bind(guardedIotaI mode r fe d(EApp v a))(fun red=>match red with
    |Some e=>S.ret(Continue(mkAppN e rest))|None=>next(EApp v a)end).
Fixpoint whnfAppI mode r fe d v args{struct args}:S.CheckCM Step:=match args with
  |[]=>S.ret(Done v)|a::rest=>match v with
    |ELam _ body=>betaPeelI body[a]rest
    |_=>advanceI mode r fe d v a rest(fun e=>whnfAppI mode r fe d e rest)end end.

Theorem iota_refines mode r q fe d e:C.Related r q->S.Refines(iotaRecI mode r fe d e)(CachedIotaReduction.iotaRecI mode q fe d e).
Proof.
 intro Same;unfold iotaRecI,CachedIotaReduction.iotaRecI;destruct(getAppFn e);try apply S.ret_refines.
 destruct(SourceIndex.find fe n)as[ci|];[destruct ci|];try apply S.ret_refines.
 repeat match goal with |- S.Refines(if ?b then _ else _)(if ?b then _ else _)=>destruct b end;try apply S.ret_refines.
 apply S.bind_refines;[apply SourceDiagnosticMajor.prepare_refines;exact Same|intro;apply SourceDiagnosticFire.prepared_refines;exact Same].
Qed.
Theorem projection_refines mode r q fe d sn i c:C.Related r q->S.Refines(reduceProjCoreI mode r fe d sn i c)(CachedProjectionReduction.reduceProjCoreI mode q fe d sn i c).
Proof.
 intro Same;unfold reduceProjCoreI,CachedProjectionReduction.reduceProjCoreI;apply S.bind_refines;
 [apply SourceDiagnosticRescueCalls.projection_refines;exact Same|intro;apply S.ret_refines].
Qed.
Theorem beta_refines args:forall t acc,S.Refines(betaPeelI t acc args)(CachedReductionSyntax.betaPeelI t acc args).
Proof.
 induction args as[|a args IH];intros t acc.
 - cbn[betaPeelI CachedReductionSyntax.betaPeelI];apply S.bind_refines;[apply E.bulk_refines|intro;apply S.ret_refines].
 - destruct t;try(apply IH).
   all:cbn[betaPeelI CachedReductionSyntax.betaPeelI];apply S.bind_refines;[apply E.bulk_refines|intro e].
   all:apply S.bind_refines;[intro s;reflexivity|intro;apply S.ret_refines].
Qed.
Theorem guarded_refines mode r q fe d e:C.Related r q->
 S.Refines(guardedIotaI mode r fe d e)(CachedSpinalReduction.guardedIotaI mode q fe d e).
Proof.
 intro Same;unfold guardedIotaI,CachedSpinalReduction.guardedIotaI;destruct(CachedReductionSyntax.iotaArityOk fe e);[apply iota_refines;exact Same|apply S.ret_refines].
Qed.
Theorem advance_refines mode r q fe d v a rest next old:C.Related r q->
 (forall e,S.Refines(next e)(old e))->S.Refines(advanceI mode r fe d v a rest next)(CachedSpinalReduction.advanceI mode q fe d v a rest old).
Proof.
 intros Same Next;unfold advanceI,CachedSpinalReduction.advanceI;apply S.bind_refines;
 [apply guarded_refines;exact Same|intros[e|];[apply S.ret_refines|apply Next]].
Qed.
Theorem app_refines mode r q fe d args:C.Related r q->forall v,
 S.Refines(whnfAppI mode r fe d v args)(CachedSpinalReduction.whnfAppI mode q fe d v args).
Proof.
 intro Same;induction args;intro v;[apply S.ret_refines|].
 destruct v;try(apply beta_refines).
 all:cbn[whnfAppI CachedSpinalReduction.whnfAppI];apply advance_refines;[exact Same|exact IHargs].
Qed.
End SourceDiagnosticHeadReduction.
Print Assumptions SourceDiagnosticHeadReduction.iota_refines.
Print Assumptions SourceDiagnosticHeadReduction.app_refines.
