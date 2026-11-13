(** Runtime universe tests use the representative sort retained by the
    actual stored capability, including its declared parameter support. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax LevelCompare StoredLfpDatum StoredCapabilitySyntax
  SourceNeverPropMajor PlainNeverPropUniverse IotaExecution.
Unset Implicit Arguments.
Module StoredCapabilityUniverse.
Section Universe.
Context{V:Type}.
Theorem positive:forall env(datum:StoredLfpDatum.Data V)m former caps,
  StoredCapabilitySyntax.Holds env datum->m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd former caps)->
  forall rule ctor levels us phi psi,
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst(StoredLfpDatum.member datum m)levels->
  rr_k rule=false->IotaExecution.iotaCase3 env rule ctor us=false->
  (forall n,In n(cv_lparams former)->psi n=UniverseCompare.substFn phi(cv_lparams former)us n)->
  StoredLfpDatum.level datum psi<>0.
Proof.
  intros env datum m former caps holds member lookup rule ctor levels us phi psi head nonK noCase agrees.
  destruct(StoredCapabilitySyntax.selected env datum holds m former caps member lookup)
    as[[sort[flag[declared reading]]]kflag].
  rewrite(reading psi),(PlainNeverPropUniverse.eval_on sort(cv_lparams former)declared
    psi(UniverseCompare.substFn phi(cv_lparams former)us)agrees).
  exact(SourceNeverPropMajor.positive env rule ctor(StoredLfpDatum.member datum m)levels former caps sort us phi
    head lookup flag nonK noCase).
Qed.
Theorem preserving:forall env(datum:StoredLfpDatum.Data V)m former caps,
  StoredCapabilitySyntax.Holds env datum->m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd former caps)->
  forall rule ctor levels us phi,
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst(StoredLfpDatum.member datum m)levels->
  rr_k rule=false->IotaExecution.iotaCase3 env rule ctor us=false->
  StoredLfpDatum.level datum(UniverseCompare.substFn phi(cv_lparams former)us)<>0.
Proof.
  intros;eapply positive;try eassumption;intros;reflexivity.
Qed.
End Universe.
End StoredCapabilityUniverse.
Print Assumptions StoredCapabilityUniverse.positive.
