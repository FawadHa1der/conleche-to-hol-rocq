(** The retained K capability and the constructed BlockOk ordering give
    the exact singleton nullary nestContainer result consumed by classes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity StoredLfpDatum StoredCapabilitySyntax StoredContainerCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCapabilityContainer.
Theorem singleton:forall V env ctx(datum:StoredLfpDatum.Data V),
  StoredCapabilitySyntax.Holds env datum->StoredContainerCoverage.BlockOk env ctx datum->
  forall m cv caps,m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->caps_ruleK caps=true->
  exists ctor,BlockPositivity.nestContainer ctx(StoredLfpDatum.member datum m)=Some(caps_nparams caps,[(ctor,0)]) /\
    Env_find env(StoredLfpDatum.constructorName datum m 0)=Some(CICtor ctor(caps_nparams caps)0).
Proof.
  intros V env ctx datum laws metadata m cv caps member found isK.
  destruct(StoredCapabilitySyntax.selected env datum laws m cv caps member found)as[sort flag].
  destruct(flag isK)as[count[ctor lookup]].
  destruct(StoredContainerCoverage.constructors env ctx datum metadata m member)as[np[entries[run[size ordered]]]].
  rewrite count in size;destruct entries as[|[actual nf][|other rest]];cbn in size;try discriminate.
  pose proof(ordered 0 actual nf eq_refl)as seen;rewrite lookup in seen;inversion seen;subst actual np nf.
  exists ctor;auto.
Qed.
End StoredCapabilityContainer.
Print Assumptions StoredCapabilityContainer.singleton.
