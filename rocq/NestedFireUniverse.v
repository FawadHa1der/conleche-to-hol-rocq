(** Actual auxiliary firing compares the constructor instance with the
    declared target levels after recursor substitution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax LevelCompare BlockInstall IotaExecution IotaRunFacts
  PlainFireUniverse PlainNeverPropUniverse SourceLevelSupport.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFireUniverse.
Import BlockInstallation.
Lemma values:forall ks xs ys phi psi,
  map(Level_eval phi)xs=map(Level_eval psi)ys->forall n,
  Level_substFn phi ks xs n=Level_substFn psi ks ys n.
Proof.
  induction ks as[|k ks ih];intros[|x xs][|y ys]phi psi equal n;
    unfold Level_substFn;cbn[Level_subst_go map]in *;try reflexivity;try discriminate.
  injection equal as head tail;destruct(Name_eqb k n);[exact head|apply ih;exact tail].
Qed.
Lemma substituted:forall ks us levels theta,
  length us=length ks->Forall(fun l=>Level_allParamsDefined ks l=true)levels->
  map(Level_eval theta)(map(UniverseCompare.subst ks us)levels)=
    map(Level_eval(Level_substFn theta ks us))levels.
Proof.
  intros ks us levels theta arity declared;induction declared;cbn[map];[reflexivity|].
  rewrite UniverseCompare.eval_subst,IHdeclared;f_equal.
  apply(PlainNeverPropUniverse.eval_on x ks H);intros n member.
  exact(SourceLevelSupport.substitutions_agree ks us theta(eq_sym arity)n member).
Qed.
Theorem checked:forall mode ops env d rcv mi rp rule ctor us ctorUs args margs levels pins,
  verifiedChecks mode=true->rr_fire rule=FireNested levels pins->
  IotaExecution.iotaCase3 env rule ctor(fst(IotaExecution.recFireComparands rule(cv_lparams rcv)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops env d rcv mi rp rule ctor us ctorUs args margs=ret true->
  length us=length(cv_lparams rcv)->length levels=length(cv_lparams ctor)->
  Forall(fun l=>Level_allParamsDefined(cv_lparams rcv)l=true)levels->
  forall theta n,In n(cv_lparams ctor)->
  Level_substFn theta(cv_lparams ctor)ctorUs n=
    UniverseCompare.substFn(Level_substFn theta(cv_lparams rcv)us)(cv_lparams ctor)levels n.
Proof.
  intros mode ops env d rcv mi rp rule ctor us ctorUs args margs levels pins verified nested case3 fire
    recArity targetArity declared theta n member.
  pose proof(proj1(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ fire verified case3))as compared.
  unfold IotaExecution.recFireComparands in compared;rewrite nested in compared;cbn[fst]in compared.
  pose proof(UniverseCompare.isEquivList_sound _ _ compared theta)as equal.
  rewrite(substituted _ _ _ _ recArity declared)in equal.
  rewrite(values _ _ _ _ _ equal n).
  symmetry;exact(SourceLevelSupport.substitutions_agree _ _ _ (eq_sym targetArity)n member).
Qed.
End NestedFireUniverse.
Print Assumptions NestedFireUniverse.checked.
