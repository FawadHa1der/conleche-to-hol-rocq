(** Every reached mutual member satisfies ContN2 in the recorded frozen
    model. Parameter counts and common universe names come from actual
    constructor-reading/no-constructor metadata, and the group supplies
    each executed N2 check. The resulting index-set and hole-family
    equalities use each member's separate index universe. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare BlockInstall BlockPositivity OpenTyping
  SourceFrame HoleMono StoredLfpDatum StoredFormerSyntax StoredContainerCoverage StoredContainerGroup
  StoredConstructorReading StoredConstructorFacts StoredPreservingN2 TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module StoredPreservingContainerN2.
Import BlockInstallation BlockPositivity OpenTyping.
Section Agreement.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Theorem group:forall hi us ds grp d,StoredContainerGroup.Facts ctx datum hi us ds grp->
  (exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries))->
  Forall(SourceFrame.Frame d)ds->exists lps,
    (forall m,m<StoredLfpDatum.members datum->exists cv caps,
      Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)/\cv_lparams cv=lps) /\
    forall phi m,m<StoredLfpDatum.members datum->forall rho rho',
    HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles d(ctxNumParams ctx)hi)rho rho'->
    TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
      (UniverseCompare.substFn phi lps us)
      (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))ds)rho)
      (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho'(readAt d a))ds)rho')
      (StoredLfpDatum.indexFields datum m(UniverseCompare.substFn phi lps us)).
Proof.
  intros hi us ds grp d facts[entries container]frames.
  destruct grp as[|[head ty]rest];[exfalso;exact(StoredContainerGroup.nonempty _ _ _ _ _ _ facts eq_refl)|].
  destruct(StoredContainerGroup.members _ _ _ _ _ _ facts(head,ty)(or_introl eq_refl))as[head_m[head_bound head_name]].
  cbn[fst]in head_name;cbn[hd fst]in container.
  destruct(StoredFormerSyntax.telescope env cval datum syntax head_m head_bound)
    as[cv[caps[head_lookup raw]]].
  destruct(StoredConstructorFacts.block C M H env ctx datum readings metadata head_m head_bound cv caps(length ds)entries
    head_lookup ltac:(rewrite <-head_name;exact container))as[lps[common[count[level other]]]].
  exists lps;split;[exact common|intros phi m bound rho rho' agree].
  destruct(common m bound)as[cvm[capsm[found member_levels]]].
  destruct(StoredContainerGroup.all_members V ctx datum hi us ds((head,ty)::rest)
    (StoredConstructorReading.names C M H datum env readings)facts m bound)as[_ member].
  apply in_map_iff in member as[p[name belongs]].
  destruct(StoredContainerGroup.instantiated _ _ _ _ _ _ facts p belongs)as[ni checked].
  rewrite name in checked.
  assert(parameters:length ds=length(StoredLfpDatum.ownParams datum m(UniverseCompare.substFn phi(cv_lparams cvm)us))).
  { rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound),count;reflexivity. }
  pose proof(StoredPreservingN2.member C M H env cval datum syntax ctx hi m cvm capsm us ds ni(snd p)d bound found lookup checked
    frames phi parameters rho rho' agree)as domains.
  rewrite member_levels in domains;exact domains.
Qed.
Theorem index_sets:forall hi us ds grp d,StoredContainerGroup.Facts ctx datum hi us ds grp->
  (exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries))->
  Forall(SourceFrame.Frame d)ds->exists lps,forall phi m,m<StoredLfpDatum.members datum->forall rho rho',
    HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles d(ctxNumParams ctx)hi)rho rho'->
    StoredLfpDatum.indices C M H datum(UniverseCompare.substFn phi lps us)
      (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))ds)rho)m=
    StoredLfpDatum.indices C M H datum(UniverseCompare.substFn phi lps us)
      (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho'(readAt d a))ds)rho')m.
Proof.
  intros hi us ds grp d facts container frames;destruct(group hi us ds grp d facts container frames)as[lps[common domains]].
  exists lps;intros phi m bound rho rho' agree;apply TelescopeAgreement.index_set;exact(domains phi m bound rho rho' agree).
Qed.
Theorem hole_values:forall hi us ds grp d,StoredContainerGroup.Facts ctx datum hi us ds grp->
  (exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries))->
  Forall(SourceFrame.Frame d)ds->exists lps,forall phi m,m<StoredLfpDatum.members datum->forall rho rho',
    HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles d(ctxNumParams ctx)hi)rho rho'->forall X,
    StoredLfpDatum.holeValue C M H datum(UniverseCompare.substFn phi lps us)
      (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))ds)rho)X m=
    StoredLfpDatum.holeValue C M H datum(UniverseCompare.substFn phi lps us)
      (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho'(readAt d a))ds)rho')X m.
Proof.
  intros hi us ds grp d facts container frames;destruct(group hi us ds grp d facts container frames)as[lps[common domains]].
  exists lps;intros phi m bound rho rho' agree X;apply TelescopeAgreement.hole_family;exact(domains phi m bound rho rho' agree).
Qed.
End Agreement.
End StoredPreservingContainerN2.
Print Assumptions StoredPreservingContainerN2.group.
Print Assumptions StoredPreservingContainerN2.index_sets.
Print Assumptions StoredPreservingContainerN2.hole_values.
