(** The exact Quot.lift run with an arbitrary major argument. Successful
    preparation preserves the prefix used by the firing certificates. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BasisSyntax IotaExecution IotaRunFacts
  MajorPreparation QuotIota QuotIotaExecution SourceQuotExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotPreparedExecution.
Import BlockInstallation IotaExecution.
Module B := BasisSyntax.
Module E := QuotIotaExecution.
Section Execution.
Variable env:Env.
Hypothesis find_lift:Env_find env quotLiftName=Some B.quotLiftStored.
Lemma decompose : forall mode calls d u v A R D f h major,
  MajorPreparation.runIota mode calls env d
    (mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])=
  (prepared <- MajorPreparation.prepareMajor mode calls env d quotLiftName [E.liftRule] major ;;
    iotaPrepared mode(MajorPreparation.fullOps calls)env d
      (toConstantVal B.quotLiftStored)5 5[E.liftRule][u;v][A;R;D;f;h;major]prepared).
Proof.
  intros;cbn[MajorPreparation.runIota iotaRec mkAppN getAppFn getAppArgs].
  rewrite find_lift;reflexivity.
Qed.
Lemma prepared_major_irrelevant : forall mode ops d u v A R D f h major other prepared,
  iotaPrepared mode ops env d(toConstantVal B.quotLiftStored)5 5[E.liftRule][u;v]
    [A;R;D;f;h;major]prepared=
  iotaPrepared mode ops env d(toConstantVal B.quotLiftStored)5 5[E.liftRule][u;v]
    [A;R;D;f;h;other]prepared.
Proof.
  intros;unfold iotaPrepared;destruct(getAppFn prepared);try reflexivity.
  destruct(Env_find env n)as[ci|];[|reflexivity];destruct ci;try reflexivity.
  cbn[find];destruct(Name_eqb(rr_ctor E.liftRule)n);[|reflexivity].
  reflexivity.
Qed.
Theorem success : forall mode calls d u v A R D f h major reduct,
  MajorPreparation.runIota mode calls env d
    (mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])=ret(Some reduct) ->
  exists prepared,
    MajorPreparation.prepareMajor mode calls env d quotLiftName[E.liftRule]major=ret prepared /\
    MajorPreparation.isCtorApp env prepared=true /\
    MajorPreparation.runIota mode calls env d
      (mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;prepared])=ret(Some reduct).
Proof.
  intros mode calls d u v A R D f h major reduct hr;rewrite decompose in hr.
  apply bind_ok in hr as[prepared[hp hr]].
  destruct(IotaRunFacts.prepared_success mode(MajorPreparation.fullOps calls)env d
    (toConstantVal B.quotLiftStored)5 5[E.liftRule][u;v][A;R;D;f;h;major]prepared reduct hr)
    as[cj[usj[cvj[np[nf[rl[hh[hfind rest]]]]]]]].
  assert(hctor:MajorPreparation.isCtorApp env prepared=true).
  { unfold MajorPreparation.isCtorApp;rewrite hh,hfind;reflexivity. }
  exists prepared;split;[exact hp|split;[exact hctor|]].
  rewrite decompose,MajorPreparation.prepareMajor_ctor by exact hctor;cbn[bind ret].
  rewrite <-prepared_major_irrelevant with(major:=major);exact hr.
Qed.
End Execution.
Section Constructor.
Variable env:Env.
Hypothesis find_mk:Env_find env quotMkName=Some B.quotMkRaw.
Theorem prepared_shape : forall mode ops d u v A R D f h major prepared reduct,
  iotaPrepared mode ops env d(toConstantVal B.quotLiftStored)5 5[E.liftRule][u;v]
    [A;R;D;f;h;major]prepared=ret(Some reduct) ->
  exists us A' R' a,prepared=mkAppN(EConst quotMkName us)[A';R';a] /\
    fireCheck mode ops env d(toConstantVal B.quotLiftStored)5 5 E.liftRule
      (toConstantVal B.quotMkRaw)[u;v]us[A;R;D;f;h;major][A';R';a]=ret true /\
    reduct=mkAppN(instantiateLevels[uParamName;vParamName][u;v]QuotIota.liftRhs)[A;R;D;f;h;a].
Proof.
  intros mode ops d u v A R D f h major prepared reduct hr.
  destruct(IotaRunFacts.prepared_success mode ops env d(toConstantVal B.quotLiftStored)5 5
    [E.liftRule][u;v][A;R;D;f;h;major]prepared reduct hr)
    as[cj[us[cvj[np[nf[rl[hh[hfind[hrl[hlen[hfire hout]]]]]]]]]]].
  destruct(IotaRunFacts.selected_rule_stored [E.liftRule]cj rl hrl)as[hin he].
  destruct hin as[<-|[]];change(quotMkName=cj)in he;subst cj.
  rewrite find_mk in hfind;inversion hfind;subst cvj np nf.
  change(length(getAppArgs prepared)=3)in hlen.
  destruct(getAppArgs prepared)as[|A' args]eqn:ha;[discriminate|].
  destruct args as[|R' args];[discriminate|];destruct args as[|a args];[discriminate|].
  destruct args;[|discriminate].
  exists us,A',R',a;split.
  - pose proof(mkAppN_getApp prepared)as he;rewrite hh,ha in he;exact(eq_sym he).
  - split;[exact hfire|exact hout].
Qed.
End Constructor.
End SourceQuotPreparedExecution.
Print Assumptions SourceQuotPreparedExecution.success.
Print Assumptions SourceQuotPreparedExecution.prepared_shape.
