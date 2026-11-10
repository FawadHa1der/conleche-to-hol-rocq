(** Structure eta value laws persist when existing families and their
    constructors retain their lookup and leaf valuation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall SourceModelExtension
  SourceProjectionInvariant SourceEtaValues.
Unset Implicit Arguments.
Module SourceEtaInvariant.
Definition Targets env:=forall T former caps,Env_find env T=Some(CIInd former caps)->caps_eta caps=true->
  Name_mem T reservedBasisNames=false->exists ctor np nf,Env_find env(caps_etaCtor caps)=Some(CICtor ctor np nf).
Lemma empty:Targets Env_empty.
Proof. intros T former caps hf;discriminate. Qed.
Section Preservation.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds env cval next nextval.
Theorem transfer:
  (forall T former caps,Env_find next T=Some(CIInd former caps)->caps_eta caps=true->Name_mem T reservedBasisNames=false->
    Env_find env T=Some(CIInd former caps))->
  Targets env->SourceEtaValues.Holds env cval->SourceEtaValues.Holds next nextval.
Proof.
  intros back targets old T former caps c ctor np nf hT hc heta hname hresT hresC hlevels
    phi us vs xs ps major hu hv heq hx hp hcs hts ht hm hne hmajor hparams hfields.
  pose proof(back T former caps hT heta hresT)as hT0.
  destruct(targets T former caps hT0 heta hresT)as[ctor0[np0[nf0 hc0]]];rewrite hname in hc0.
  pose proof(SourceModelExtension.lookup env cval next nextval extension c _ hc0)as hret;
    rewrite hc in hret;inversion hret;subst ctor0 np0 nf0.
  rewrite(SourceProjectionInvariant.head env cval next nextval extension c _ hc0)in hcs,hne|-*.
  rewrite(SourceProjectionInvariant.head env cval next nextval extension T _ hT0)in hts,ht,hm.
  exact(old T former caps c ctor np nf hT0 hc0 heta hname hresT hresC hlevels phi us vs xs ps major
    hu hv heq hx hp hcs hts ht hm hne hmajor hparams hfields).
Qed.
End Preservation.
End SourceEtaInvariant.
Print Assumptions SourceEtaInvariant.transfer.
