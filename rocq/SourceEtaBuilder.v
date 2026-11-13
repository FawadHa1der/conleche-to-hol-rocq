(** Installed eta fabrication retains the constructor witness and the
    projected application slots, not merely a conditional value equality.
    New families must construct this law from their assigned payloads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  SourceProjectionTypes SourceModelExtension SourceProjectionInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEtaBuilder.
Section Builder.
Context{V:Type}{ST:SetTheory V}.
Definition Reconstruct(env:Env)(cval:Name->(Name->nat)->V)
  (T:Name)(former:ConstantVal)(caps:IndCaps)(ctor:ConstantVal):Prop:=
  forall phi us ps major,
    length us=length(cv_lparams ctor)->length ps=caps_etaParams caps->
    IsTy(SpineModel.apps(SourceProjectionTypes.head cval env phi T us)ps)->
    major ∈ˢ SpineModel.apps(SourceProjectionTypes.head cval env phi T us)ps->major<>pt->
    let fields:=map(fun i=>field(S i)major)(seq 0(caps_etaFields caps))in
    SpineModel.Slots(SourceProjectionTypes.head cval env phi(caps_etaCtor caps)us)(ps++fields) /\
    SpineModel.apps(SourceProjectionTypes.head cval env phi(caps_etaCtor caps)us)(ps++fields)=major.
Definition At(env:Env)(cval:Name->(Name->nat)->V)(T:Name)(former:ConstantVal)(caps:IndCaps):Prop:=
  exists ctor np nf,Env_find env(caps_etaCtor caps)=Some(CICtor ctor np nf) /\
    cv_lparams ctor=cv_lparams former /\Reconstruct env cval T former caps ctor.
Definition Holds(env:Env)(cval:Name->(Name->nat)->V):Prop:=forall T former caps,
  Env_find env T=Some(CIInd former caps)->caps_eta caps=true->At env cval T former caps.
Lemma empty:forall cval,Holds Env_empty cval.
Proof. intros cval T former caps lookup;discriminate. Qed.
Theorem at_extension:forall env cval next nextval,
  SourceModelExtension.Holds env cval next nextval->forall T former caps,
  Env_find env T=Some(CIInd former caps)->At env cval T former caps->At next nextval T former caps.
Proof.
  intros env cval next nextval growth T former caps found[ctor[np[nf[lookup[levels builder]]]]].
  exists ctor,np,nf;split;[exact(SourceModelExtension.lookup _ _ _ _ growth _ _ lookup)|split;[exact levels|]].
  intros phi us ps major count size typed member nonpoint fields.
  rewrite(SourceProjectionInvariant.head _ _ _ _ growth _ _ found)in typed,member.
  rewrite(SourceProjectionInvariant.head _ _ _ _ growth _ _ lookup).
  exact(builder phi us ps major count size typed member nonpoint).
Qed.
Theorem transfer:forall env cval next nextval,
  SourceModelExtension.Holds env cval next nextval->
  (forall T former caps,Env_find next T=Some(CIInd former caps)->caps_eta caps=true->
    Env_find env T=Some(CIInd former caps))->Holds env cval->Holds next nextval.
Proof.
  intros env cval next nextval growth back old T former caps found eta.
  exact(at_extension env cval next nextval growth T former caps(back T former caps found eta)
    (old T former caps(back T former caps found eta)eta)).
Qed.
Theorem extend:forall env cval next nextval,
  SourceModelExtension.Holds env cval next nextval->Holds env cval->
  (forall T former caps,Env_find next T=Some(CIInd former caps)->caps_eta caps=true->Env_find env T=None->
    At next nextval T former caps)->Holds next nextval.
Proof.
  intros env cval next nextval growth old fresh T former caps found eta.
  destruct(Env_find env T)as[ci|]eqn:lookup;[|exact(fresh T former caps found eta lookup)].
  pose proof(SourceModelExtension.lookup _ _ _ _ growth T ci lookup)as retained.
  rewrite found in retained;inversion retained;subst ci.
  exact(at_extension env cval next nextval growth T former caps lookup(old T former caps lookup eta)).
Qed.
End Builder.
End SourceEtaBuilder.
Print Assumptions SourceEtaBuilder.extend.
