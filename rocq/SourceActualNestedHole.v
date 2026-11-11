(** The actual named former applied to checked nested-key parameters
    inhabits its exact specialized source annotation. The proof uses the
    stored raw signature and fitted parameter prefix, including Prop;
    no equality with a chosen candidate hole function is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono SpineModel SourceSpines SourceFrame
  CachedStoredFrames NestCrestFrames StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels
  StoredCanonicalHole StoredContainerLeaf FittedSpine FittedApplication NestedParameterReading NestedSubstitutionReading SourceLevelInstance
  ResolvedReading SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceActualNestedHole.
Import BlockInstallation BlockPositivity OpenTyping.
Section Holes.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Local Abbreviation frozen:=(StoredLfpDatum.frozenEnv datum).
Local Abbreviation values:=(StoredLfpDatum.frozenValues datum).
Theorem specialized:forall m cv caps us ds ty hi phi rho base,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  length us=length(cv_lparams cv)->instPisWith ds(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some ty->
  Forall(SourceFrame.Frame hi)ds->
  (forall a,In a ds->WellDenoted cval env phi rho(readAt hi a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi hi rho ds in
  let params:=HoleMonotonicity.consList ps base in
  length ds=length(StoredLfpDatum.params datum psi)->StoredLfpDatum.ParameterSat C M H datum psi params->
  SourceFrame.Frame hi ty/\FlatPositivityMono.TypeAt cval env phi rho hi ty/\
  P.mem C(interp cval env phi rho(readAt hi(mkAppN(EConst(StoredLfpDatum.member datum m)us)ds)))
    (interp cval env phi rho(readAt hi ty)).
Proof.
  intros m cv caps us ds ty hi phi rho base bound found arity run frames arguments psi ps params count satisfied.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[lookup[rawBound[closed[declared[support shape]]]]]]].
  rewrite found in lookup;inversion lookup;subst other info.
  destruct(shape psi)as[s[type level]].
  assert(bounded:bvarBound(cv_type cv)=0)by(pose proof(proj1(SourceFrame.bounded_spec _ 0)rawBound);lia).
  assert(framed:SourceFrame.Frame hi ty).
  { apply(NestCrestFrames.instantiate ds(instantiateLevels(cv_lparams cv)us(cv_type cv))ty hi frames);[|exact run].
    exact(CachedStoredFrames.closed_levels hi(cv_lparams cv)us(cv_type cv)closed bounded). }
  assert(owncount:length(StoredLfpDatum.ownParams datum m psi)=length ds).
  { rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound);symmetry;exact count. }
  assert(fit:HoleMonotonicity.SpineFit values frozen psi base(StoredLfpDatum.ownParams datum m psi)ps).
  { apply FittedSpine.fixed;[unfold ps,NestedSubstitutionReading.readValues;rewrite length_map;exact(eq_sym owncount)|].
    exact(StoredLfpDatum.parameter_sat C M H datum cval clause m bound psi params satisfied). }
  destruct(signature m bound psi base)as[tail[denoted member]].
  destruct(StoredCanonicalHole.sort_tail values frozen psi _ base tail s denoted)as[rawTyped rawSort].
  rewrite <-type in rawTyped,rawSort.
  destruct(@Env_find_In _ _ _ found)as[inside name].
  pose proof(proj2(em_mem model(CIInd cv caps)inside psi base))as rawMember.
  change(cval(cv_name cv)psi ∈ˢ interp cval env psi base(cv_type cv))in rawMember.
  change(cv_name cv=StoredLfpDatum.member datum m)in name.
  rewrite name in rawMember.
  rewrite(ResolvedReading.interp_resolved values cval frozen env
    (SourceModelExtension.lookup _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax))
    (SourceModelExtension.values _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax))
    (cv_type cv) support psi base)in rawMember.
  assert(strip:InductiveBlocks.stripPis(length ds)(cv_type cv)=
    Some(StoredLfpDatum.ownParams datum m psi,InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)(ESort s))).
  { rewrite type,<-owncount,StoredContainerLeaf.mkPis_append;apply StoredContainerLeaf.strip_prefix. }
  destruct(NestedParameterReading.specialized frozen values env cval(StoredFormerSyntax.frozen env cval datum syntax)
    (StoredFormerSyntax.levels env cval datum syntax)(cv_type cv)ds(StoredLfpDatum.ownParams datum m psi)
    (InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)(ESort s))ty hi(cv_lparams cv)us phi rho base
    closed bounded support strip run frames arguments rawTyped rawSort fit)as[typed equal].
  split;[exact framed|split;[exact typed|]].
  rewrite equal,SourceSpines.reading,SpineModel.interp_apps;cbn[readAt closeN interp];rewrite found;cbn[toConstantVal].
  assert(head:cval(StoredLfpDatum.member datum m)(Level_substFn phi(cv_lparams cv)us)=cval(StoredLfpDatum.member datum m)psi).
  { etransitivity;[apply(@em_cval_congr V ST env model);exact(SourceLevelInstance.restricted _ _ _ arity)|].
    exact(StoredFormerLevels.named env cval datum levels m cv caps bound found psi). }
  rewrite head,map_map;change(P.mem C(SpineModel.apps(cval(StoredLfpDatum.member datum m)psi)ps)
    (interp values frozen psi params(InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)(ESort s)))).
  apply(FittedApplication.member values frozen psi _ ps base _ _ fit).
  - rewrite <-StoredContainerLeaf.mkPis_append,<-type;exact rawTyped.
  - rewrite <-StoredContainerLeaf.mkPis_append,<-type;exact rawMember.
Qed.
End Holes.
End SourceActualNestedHole.
Print Assumptions SourceActualNestedHole.specialized.
