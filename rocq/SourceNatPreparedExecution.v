(** Exact Nat iota execution after source major preparation, including the
    constructor spines accepted without a universe-arity runtime check. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BasisSyntax IotaExecution IotaRunFacts MajorPreparation NatIota.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNatPreparedExecution.
Import BlockInstallation IotaExecution.
Module B:=BasisSyntax.
Definition rules:=match B.natRecRaw with CIRec _ _ _ rs=>rs|_=>[]end.
Definition zeroRule:=match rules with r::_=>r|_=>B.rule natZeroName 0(EBVar 0)end.
Definition succRule:=match rules with _::r::_=>r|_=>B.rule natSuccName 1(EBVar 0)end.
Lemma no_eta : forall rl,In rl rules ->rr_eta rl=false.
Proof. intros rl[<-|[<-|[]]];reflexivity. Qed.
Section Execution.
Variable env:Env.
Hypothesis find_zero:Env_find env natZeroName=Some B.natZeroRaw.
Hypothesis find_succ:Env_find env natSuccName=Some B.natSuccRaw.
Hypothesis find_rec:Env_find env natRecName=Some B.natRecRaw.
Lemma decompose : forall mode calls d l motive z s major,
  MajorPreparation.runIota mode calls env d(mkAppN(EConst natRecName[l])[motive;z;s;major])=
  (prepared <- MajorPreparation.prepareMajor mode calls env d natRecName rules major ;;
    iotaPrepared mode(MajorPreparation.fullOps calls)env d(toConstantVal B.natRecRaw)3 3
      rules[l][motive;z;s;major]prepared).
Proof.
  intros;cbn[MajorPreparation.runIota iotaRec mkAppN getAppFn getAppArgs];rewrite find_rec;reflexivity.
Qed.
Theorem success : forall mode calls d l motive z s major reduct,
  MajorPreparation.runIota mode calls env d(mkAppN(EConst natRecName[l])[motive;z;s;major])=ret(Some reduct) ->
  exists prepared,MajorPreparation.prepareMajor mode calls env d natRecName rules major=ret prepared /\
    ((exists us,prepared=EConst natZeroName us /\
      reduct=mkAppN(instantiateLevels[uParamName][l]NatIota.zeroRhs)[motive;z;s]) \/
     (exists us n,prepared=EApp(EConst natSuccName us)n /\
      reduct=mkAppN(instantiateLevels[uParamName][l]NatIota.succRhs)[motive;z;s;n])).
Proof.
  intros mode calls d l motive z s major reduct hr;rewrite decompose in hr.
  apply bind_ok in hr as[prepared[hp hr]];exists prepared;split;[exact hp|].
  destruct(IotaRunFacts.prepared_success mode(MajorPreparation.fullOps calls)env d(toConstantVal B.natRecRaw)3 3
    rules[l][motive;z;s;major]prepared reduct hr)
    as[cj[us[cvj[np[nf[rl[hh[hfind[hrl[hlen[hfire hout]]]]]]]]]]].
  destruct(IotaRunFacts.selected_rule_stored rules cj rl hrl)as[hin he].
  change(zeroRule=rl \/ succRule=rl \/ False)in hin.
  destruct hin as[<-|[<-|[]]].
  - change(natZeroName=cj)in he;subst cj;rewrite find_zero in hfind;inversion hfind;subst cvj np nf.
    change(length(getAppArgs prepared)=0)in hlen;apply length_zero_iff_nil in hlen.
    left;exists us;split.
    + pose proof(mkAppN_getApp prepared)as hx;rewrite hh,hlen in hx;exact(eq_sym hx).
    + rewrite hlen in hout;exact hout.
  - change(natSuccName=cj)in he;subst cj;rewrite find_succ in hfind;inversion hfind;subst cvj np nf.
    change(length(getAppArgs prepared)=1)in hlen.
    destruct(getAppArgs prepared)as[|n args]eqn:ha;[discriminate|];destruct args;[|discriminate].
    right;exists us,n;split.
    + pose proof(mkAppN_getApp prepared)as hx;rewrite hh,ha in hx;exact(eq_sym hx).
    + exact hout.
Qed.
End Execution.
End SourceNatPreparedExecution.
Print Assumptions SourceNatPreparedExecution.success.
