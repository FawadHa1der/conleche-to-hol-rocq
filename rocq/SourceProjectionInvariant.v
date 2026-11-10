(** Installed field invariants survive semantic model extension. Parameter
    and major values remain arbitrary, so later declarations can supply
    values that were not denoted by syntax in the old environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall MajorPreparation ResolvedReading
  SourceModelExtension SourceProjectionTypes SourceProjectionFields SourceProjectionReading.
Unset Implicit Arguments.
Module SourceProjectionInvariant.
Import BlockInstallation.
Definition ConstructorNames env:=forall sn i entry,Env_findProj env sn i=Some entry->resolved env(pe_ctor entry)=true.
Definition Back env next:=forall sn i entry,Env_findProj next sn i=Some entry->Env_findProj env sn i=Some entry.
Lemma former:forall env sn i entry,Env_findProj env sn i=Some entry->exists ci,Env_find env sn=Some ci.
Proof.
  intros env sn i entry hf;unfold Env_findProj,Env_findTable in hf;destruct(Env_find env sn)as[ci|]eqn:he;[exists ci;reflexivity|discriminate].
Qed.
Section Preservation.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds env cval next nextval.
Lemma head:forall n ci,Env_find env n=Some ci->forall phi us,
  SourceProjectionTypes.head nextval next phi n us=SourceProjectionTypes.head cval env phi n us.
Proof.
  intros n ci hf phi us;unfold SourceProjectionTypes.head;cbn[interp].
  rewrite hf,(SourceModelExtension.lookup env cval next nextval extension n ci hf),
    (SourceModelExtension.leaf env cval next nextval extension n ci hf);reflexivity.
Qed.
Theorem types:Back env next->SourceProjectionTypes.Holds env cval->SourceProjectionTypes.Holds next nextval.
Proof.
  intros hb old sn i entry hf phi us ps major rho hu hp hfire hslots ht hm.
  pose proof(hb sn i entry hf)as hold;destruct(former env sn i entry hold)as[ci hc].
  rewrite(head sn ci hc)in hslots,ht,hm.
  destruct(old sn i entry hold phi us ps major rho hu hp hfire hslots ht hm)as[hw[htb hfield]].
  destruct(SourceModelExtension.denotation env cval next nextval extension _ phi _ hw)as[he hnew].
  split;[exact hnew|rewrite he;split;assumption].
Qed.
Theorem fields:Back env next->ConstructorNames env->SourceProjectionFields.Holds env cval->SourceProjectionFields.Holds next nextval.
Proof.
  intros hb hc old sn i entry hf phi us xs hu hx hi hfire hslots hne.
  pose proof(hb sn i entry hf)as hold;destruct(ResolvedReading.resolved_find env _ (hc sn i entry hold))as[ci hci].
  rewrite(head _ ci hci)in hslots,hne|-*;exact(old sn i entry hold phi us xs hu hx hi hfire hslots hne).
Qed.
End Preservation.
End SourceProjectionInvariant.
Print Assumptions SourceProjectionInvariant.types.
Print Assumptions SourceProjectionInvariant.fields.
