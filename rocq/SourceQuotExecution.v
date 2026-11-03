(** Actual Quot.lift firing evidence in every environment retaining the exact
    declarations. Prop-capable runs expose the full constructor certificates. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax LevelCompare BasisSyntax BlockInstall OpenSyntaxFacts
  IotaExecution IotaRunFacts MajorPreparation QuotIota QuotIotaExecution SourceQuotCertificates.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotExecution.
Import BlockInstallation.
Module B := BasisSyntax.
Module E := QuotIotaExecution.
Section Execution.
Variable env : Env.
Hypothesis find_quot : Env_find env quotName=Some B.quotRaw.
Hypothesis find_mk : Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_lift : Env_find env quotLiftName=Some B.quotLiftStored.
Theorem decompose : forall mode calls d u v u' A R D f h A' R' a,
  MajorPreparation.runIota mode calls env d
    (mkAppN (EConst quotLiftName [u;v]) (E.liftArgs u' A R D f h A' R' a)) =
  (ok <- IotaExecution.fireCheck mode (MajorPreparation.fullOps calls) env d
    (toConstantVal B.quotLiftStored) 5 5 E.liftRule (toConstantVal B.quotMkRaw) [u;v] [u']
    (E.liftArgs u' A R D f h A' R' a) [A';R';a] ;;
    if ok then ret (Some (mkAppN (instantiateLevels [uParamName;vParamName] [u;v] QuotIota.liftRhs)
      [A;R;D;f;h;a])) else ret None).
Proof.
  intros; cbn [MajorPreparation.runIota IotaExecution.iotaRec E.liftArgs E.mkMajor mkAppN getAppFn getAppArgs].
  rewrite find_lift.
  cbn [B.quotLiftStored B.pinRecParams B.quotLiftRaw cv_lparams cv_type IotaExecution.peelPis isSome length Nat.eqb andb List.app Nat.add nth].
  rewrite MajorPreparation.prepareMajor_ctor by
    (unfold MajorPreparation.isCtorApp; cbn [getAppFn]; rewrite find_mk; reflexivity).
  cbn [bind ret].
  unfold IotaExecution.iotaPrepared; cbn [getAppFn]; rewrite find_mk.
  cbn [map B.pinRuleParams B.quotMkRaw B.rule find Name_eqb getAppArgs rr_ctor rr_ctorParams rr_nfields Nat.eqb length List.app].
  rewrite Name_eqb_refl; reflexivity.
Qed.
Lemma case3 : forall u,
  IotaExecution.iotaCase3 env E.liftRule (toConstantVal B.quotMkRaw) [u]=
    negb (UniverseCompare.isNever (UniverseCompare.zeronessOf u)).
Proof.
  intro u; unfold IotaExecution.iotaCase3,IotaExecution.iotaCtorNeverProp,E.liftRule.
  cbn [B.quotLiftStored B.pinRecParams B.quotLiftRaw B.pinRuleParams map B.quotMkRaw B.rule IotaExecution.piResult B.ap2 getAppFn toConstantVal cv_type rr_k].
  rewrite find_quot.
  change (negb (UniverseCompare.isNever (UniverseCompare.inter (UniverseCompare.zeronessOf u) (UniverseCompare.IfAllZero [])))=
    negb (UniverseCompare.isNever (UniverseCompare.zeronessOf u))).
  rewrite UniverseCompare.inter_nil; reflexivity.
Qed.
Lemma case3_false : forall u phi,
  IotaExecution.iotaCase3 env E.liftRule (toConstantVal B.quotMkRaw) [u]=false ->
  Level_eval phi u<>0.
Proof.
  intros u phi h hz; rewrite case3 in h.
  pose proof (UniverseCompare.zeronessOf_holds u phi) as hp; rewrite hz in hp.
  destruct (UniverseCompare.zeronessOf u); cbn [UniverseCompare.isNever UniverseCompare.holds] in *; discriminate || contradiction.
Qed.
Theorem success : forall mode calls d u v u' A R D f h A' R' a reduct,
  verifiedChecks mode=true ->
  MajorPreparation.runIota mode calls env d
    (mkAppN (EConst quotLiftName [u;v]) (E.liftArgs u' A R D f h A' R' a))=ret (Some reduct) ->
  reduct=mkAppN (instantiateLevels [uParamName;vParamName] [u;v] QuotIota.liftRhs) [A;R;D;f;h;a] /\
  (IotaExecution.iotaCase3 env E.liftRule (toConstantVal B.quotMkRaw) [u]=true ->
    UniverseCompare.isEquivList [u'] [u]=Some true /\
    IotaExecution.iotaCertsFull (MajorPreparation.fullOps calls) env d (SourceQuotCertificates.mkTy u') [A';R';a]=ret true).
Proof.
  intros mode calls d u v u' A R D f h A' R' a reduct hv hr.
  rewrite decompose in hr; apply bind_ok in hr as [ok [hf hr]].
  destruct ok; [|discriminate]; inversion hr; subst reduct; split; [reflexivity|intro h3].
  pose proof (IotaRunFacts.fireCheck_success mode (MajorPreparation.fullOps calls) env d
    (toConstantVal B.quotLiftStored) 5 5 E.liftRule (toConstantVal B.quotMkRaw) [u;v] [u']
    (E.liftArgs u' A R D f h A' R' a) [A';R';a] hf hv h3) as hc.
  destruct hc as [hl [_ [ht _]]]; exact (conj hl ht).
Qed.
End Execution.
End SourceQuotExecution.
Print Assumptions SourceQuotExecution.success.
