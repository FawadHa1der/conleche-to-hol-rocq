(** The actual source container application at the preserving universe
    valuation. Named-former identity is supplied by the constructed
    persistent level-support companion; no equality of whole data is
    inferred from type membership or pointwise-global congruence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family TupleTower HoleMono SpineModel StoredLfpDatum StoredFormerSignature StoredContainerLeaf LevelCompare SourceLevelInstance.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreservingContainerLeaf.
Module D:=StoredLfpDatum.
Module HM:=HoleMonotonicity.
Section Source.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:D.Data V).
Hypothesis clause:D.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Variables(m:nat)(cv:ConstantVal)(caps:IndCaps).
Hypothesis member:m<D.members datum.
Hypothesis lookup:Env_find env(D.member datum m)=Some(CIInd cv caps).
Hypothesis congruent:forall name phi psi,(forall n,phi n=psi n)->cval name phi=cval name psi.
Hypothesis identity:forall psi,cval(D.member datum m)(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))=cval(D.member datum m)psi.
Variables(phi:Name->nat)(us:list Level)(ds is:list Expr).
Local Definition psi:=UniverseCompare.substFn phi(cv_lparams cv)us.
Local Definition term:=mkAppN(EConst(D.member datum m)us)(ds++is).
Local Definition values rho xs:=map(interp cval env phi rho)xs.
Hypothesis np:length ds=length(D.params datum psi).
Hypothesis ni:length is=length(D.indexFields datum m psi).
Theorem reading:forall rho base,WellDenoted cval env phi rho term->IsTy(interp cval env phi rho term)->
  length us=length(cv_lparams cv) /\
  D.ParameterSat C M H datum psi(HM.consList(values rho ds)base) /\
  HM.SpineFit(D.frozenValues datum)(D.frozenEnv datum)psi(HM.consList(values rho ds)base)(D.indexFields datum m psi)(values rho is) /\
  P.mem C(TupleTowers.tupW C M(D.indexLevel datum m psi)(values rho is))(D.indices C M H datum psi(HM.consList(values rho ds)base)m) /\
  interp cval env phi rho term=P.app C M(D.carrier C M H datum psi(HM.consList(values rho ds)base)m)
    (TupleTowers.tupW C M(D.indexLevel datum m psi)(values rho is)).
Proof.
  intros rho base wd typed.
  destruct(@SpineModel.wellDenoted_spine_inv V ST cval env phi(ds++is)(EConst(D.member datum m)us)rho wd)
    as[head[args slots]].
  assert(arity:length us=length(cv_lparams cv)).
  { destruct head as[ci[hf hl]];rewrite lookup in hf;inversion hf;subst ci;exact hl. }
  assert(head_value:cval(D.member datum m)(Level_substFn phi(cv_lparams cv)us)=cval(D.member datum m)psi).
  { etransitivity;[apply congruent;exact(SourceLevelInstance.restricted _ _ _ arity)|apply identity]. }
  cbn[interp]in slots;rewrite lookup in slots;rewrite map_app in slots.
  unfold term in typed|-*;rewrite SpineModel.interp_apps in typed|-*;cbn[interp]in typed|-*;rewrite lookup in typed|-*;
    rewrite map_app in typed|-*.
  cbn[toConstantVal]in slots,typed|-*;rewrite head_value in slots,typed|-*.
  destruct(StoredContainerLeaf.key_leaf C M H datum cval clause signature m member psi base(values rho ds)(values rho is))
    as[sat[fit[index equal]]];[unfold values;rewrite length_map;exact np|unfold values;rewrite length_map;exact ni|exact slots|exact typed|].
  exact(conj arity(conj sat(conj fit(conj index equal)))).
Qed.
Theorem mono:forall(R:HM.FrameRel)(base:(nat->V)->nat->V),
  (forall rho rho',R rho rho'->WellDenoted cval env phi rho term /\IsTy(interp cval env phi rho term) /\
    WellDenoted cval env phi rho' term /\IsTy(interp cval env phi rho' term))->
  Forall(HM.ConstOn cval env phi R)is->
  (forall rho rho',R rho rho'->Families.FamLe C M(D.indices C M H datum psi(HM.consList(values rho ds)(base rho))m)
    (D.carrier C M H datum psi(HM.consList(values rho ds)(base rho))m)
    (D.carrier C M H datum psi(HM.consList(values rho' ds)(base rho'))m))->
  HM.MonoOn cval env phi R term.
Proof.
  intros R base graded constant carrier rho rho' rel x hx.
  destruct(graded rho rho' rel)as[hw[ht[hw' ht']]].
  destruct(reading rho(base rho)hw ht)as[_[_[_[index equal]]]].
  destruct(reading rho'(base rho')hw' ht')as[_[_[_[_ equal']]]].
  assert(indices:values rho is=values rho' is).
  { unfold values;apply map_ext_in;intros e he;apply Forall_forall with(x:=e)in constant;[exact(constant rho rho' rel)|exact he]. }
  rewrite equal in hx;rewrite equal',<-indices.
  exact(carrier rho rho' rel _ index x hx).
Qed.
End Source.
End SourcePreservingContainerLeaf.
Print Assumptions SourcePreservingContainerLeaf.reading.
Print Assumptions SourcePreservingContainerLeaf.mono.
