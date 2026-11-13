(** Stored capability flags retain their actual construction meaning.
    The representative sort need not be syntactically the raw former sort:
    accepted former checking compares universe equivalence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts StoredLfpDatum.
Unset Implicit Arguments.
Module StoredCapabilitySyntax.
Section Capability.
Context{V:Type}.
Definition Entry(env:Env)(datum:StoredLfpDatum.Data V)(m:nat)(cv:ConstantVal)(caps:IndCaps):Prop:=
  (exists sort,caps_sortZ caps=InductiveBlocks.zeronessOf sort /\
    Level_allParamsDefined(cv_lparams cv)sort=true /\
    forall psi,StoredLfpDatum.level datum psi=Level_eval psi sort) /\
  (caps_ruleK caps=true->StoredLfpDatum.constructorCount datum m=1 /\
    exists ctor,Env_find env(StoredLfpDatum.constructorName datum m 0)=Some(CICtor ctor(caps_nparams caps)0)).
Definition Holds(env:Env)(datum:StoredLfpDatum.Data V):Prop:=
  forall m,m<StoredLfpDatum.members datum->exists cv caps,
    Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps) /\Entry env datum m cv caps.
Theorem extension:forall env next,
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->forall datum,Holds env datum->Holds next datum.
Proof.
  intros env next growth datum old m member;destruct(old m member)as[cv[caps[found[sort flag]]]].
  exists cv,caps;split;[exact(growth _ _ found)|split;[exact sort|]].
  intro isK;destruct(flag isK)as[count[ctor lookup]];split;[exact count|exists ctor;exact(growth _ _ lookup)].
Qed.
Theorem selected:forall env datum,Holds env datum->forall m cv caps,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->Entry env datum m cv caps.
Proof.
  intros env datum holds m cv caps member lookup;destruct(holds m member)as[actual[flags[found entry]]].
  rewrite lookup in found;inversion found;subst;exact entry.
Qed.
Definition Coverage(env:Env)(blocks:list(StoredLfpDatum.Data V)):Prop:=forall datum,In datum blocks->Holds env datum.
Theorem empty:forall env,Coverage env nil.
Proof. intros env datum impossible;contradiction. Qed.
Theorem append:forall env left right,Coverage env left->Coverage env right->Coverage env(left++right).
Proof. intros env left right hl hr datum member;apply in_app_iff in member as[member|member];auto. Qed.
Theorem coverage_extension:forall env next,
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->forall blocks,Coverage env blocks->Coverage next blocks.
Proof. intros env next growth blocks old datum member;exact(extension env next growth datum(old datum member)). Qed.
End Capability.
End StoredCapabilitySyntax.
Print Assumptions StoredCapabilitySyntax.extension.
