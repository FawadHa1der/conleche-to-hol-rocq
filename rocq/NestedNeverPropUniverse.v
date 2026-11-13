(** The auxiliary no-certificate branch uses the target's actual stored
    sort flag under the executed composed universe substitution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax LevelCompare BlockInstall IotaExecution SourceLevelSupport
  NestedFireUniverse StoredLfpDatum StoredCapabilitySyntax StoredCapabilityUniverse.
Import ListNotations.
Unset Implicit Arguments.
Module NestedNeverPropUniverse.
Import BlockInstallation.
Lemma composed:forall theta ks us target levels,
  length us=length ks->length levels=length target->
  Forall(fun l=>Level_allParamsDefined ks l=true)levels->forall n,In n target->
  UniverseCompare.substFn theta target(map(UniverseCompare.subst ks us)levels)n=
    UniverseCompare.substFn(Level_substFn theta ks us)target levels n.
Proof.
  intros theta ks us target levels arity count declared n member.
  rewrite(SourceLevelSupport.substitutions_agree target(map(UniverseCompare.subst ks us)levels)theta
    ltac:(rewrite length_map;exact(eq_sym count))n member).
  rewrite(NestedFireUniverse.values target _ levels theta(Level_substFn theta ks us)
    (NestedFireUniverse.substituted ks us levels theta arity declared)n).
  symmetry;exact(SourceLevelSupport.substitutions_agree target levels(Level_substFn theta ks us)(eq_sym count)n member).
Qed.
Theorem positive:forall V env(datum:StoredLfpDatum.Data V)m former caps,
  StoredCapabilitySyntax.Holds env datum->m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd former caps)->
  forall rule ctor rawLevels levels pins ks us ctorLps args rp theta psi,
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst(StoredLfpDatum.member datum m)rawLevels->
  rr_fire rule=FireNested levels pins->rr_k rule=false->
  IotaExecution.iotaCase3 env rule ctor(fst(IotaExecution.recFireComparands rule ks us ctorLps args rp))=false->
  length us=length ks->length levels=length(cv_lparams former)->
  Forall(fun l=>Level_allParamsDefined ks l=true)levels->
  (forall n,In n(cv_lparams former)->psi n=UniverseCompare.substFn(Level_substFn theta ks us)(cv_lparams former)levels n)->
  StoredLfpDatum.level datum psi<>0.
Proof.
  intros V env datum m former caps capability bounded found rule ctor rawLevels levels pins ks us ctorLps args rp theta psi
    head fire nonK noCase arity count declared agrees.
  unfold IotaExecution.recFireComparands in noCase;rewrite fire in noCase;cbn[fst]in noCase.
  apply(StoredCapabilityUniverse.positive env datum m former caps capability bounded found rule ctor rawLevels
    (map(UniverseCompare.subst ks us)levels)theta psi head nonK noCase).
  intros n member;rewrite agrees by exact member;symmetry;exact(composed theta ks us(cv_lparams former)levels arity count declared n member).
Qed.
End NestedNeverPropUniverse.
Print Assumptions NestedNeverPropUniverse.positive.
