(** Exact Eq.rec output after any successful source major preparation.
    Its K rule has no constructor fields, so only the old recursor prefix
    appears in the output. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BasisSyntax IotaExecution IotaRunFacts MajorPreparation EqIotaValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEqExecution.
Import BlockInstallation IotaExecution.
Module B:=BasisSyntax.
Definition rule:=match B.eqRecStored with CIRec _ _ _ (r::_)=>r|_=>B.rule eqReflName 0(EBVar 0)end.
Section Execution.
Variable env:Env.
Hypothesis find_rec:Env_find env eqRecName=Some B.eqRecStored.
Theorem output : forall mode calls d u v A a motive r b major reduct,
  MajorPreparation.runIota mode calls env d
    (mkAppN(EConst eqRecName[v;u])[A;a;motive;r;b;major])=ret(Some reduct) ->
  reduct=mkAppN(instantiateLevels[B.u1Name;uParamName][v;u]EqIotaValues.rhs)[A;a;motive;r].
Proof.
  intros mode calls d u v A a motive r b major reduct hr.
  cbn[MajorPreparation.runIota iotaRec mkAppN getAppFn getAppArgs]in hr;rewrite find_rec in hr.
  change((prepared <- MajorPreparation.prepareMajor mode calls env d eqRecName[rule]major ;;
    iotaPrepared mode(MajorPreparation.fullOps calls)env d(toConstantVal B.eqRecStored)5 4
      [rule][v;u][A;a;motive;r;b;major]prepared)=ret(Some reduct))in hr.
  apply bind_ok in hr as[prepared[hp hr]].
  destruct(IotaRunFacts.prepared_success mode(MajorPreparation.fullOps calls)env d(toConstantVal B.eqRecStored)5 4
    [rule][v;u][A;a;motive;r;b;major]prepared reduct hr)
    as[cj[us[cvj[np[nf[rl[hh[hfind[hrl[hlen[hfire hout]]]]]]]]]]].
  destruct(IotaRunFacts.selected_rule_stored [rule]cj rl hrl)as[hin he];destruct hin as[<-|[]].
  change(length(getAppArgs prepared)=2)in hlen.
  assert(hskip:skipn 2(getAppArgs prepared)=[]).
  { rewrite <-hlen;apply skipn_all. }
  change(reduct=mkAppN(instantiateLevels[B.u1Name;uParamName][v;u]EqIotaValues.rhs)
    ([A;a;motive;r]++skipn 2(getAppArgs prepared)))in hout.
  rewrite hskip,app_nil_r in hout;exact hout.
Qed.
End Execution.
End SourceEqExecution.
Print Assumptions SourceEqExecution.output.
