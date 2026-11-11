(** The retained full nested field telescope is small in the payload
    universe. Every normal domain is transported explicitly to the stored
    constructor domain; complete-spine fit equivalence is not inverted. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping FlatTeleAcc HoleMono Tuple TupleTower SourceFrame SourceClaims SourceFramedReading
  NestedPosDeriv NestedSubstitutionReading StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading
  StoredContainerCoverage StoredContainerGroup StoredGroupValues StoredFieldsTyping SourceStoredNestedDomains TelescopeDomainReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredNestedBounds.
Import BlockInstallation BlockPositivity OpenTyping.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem constructor:forall hi us ds grp c j cv np nf crest prog kinds fields res trees,
  c<StoredLfpDatum.width datum->j<StoredLfpDatum.constructorCount datum c->
  StoredContainerGroup.Facts ctx datum hi us ds grp->Forall(SourceFrame.Frame hi)ds->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->
  NoDup(cv_lparams cv)->length us=length(cv_lparams cv)->length ds=np->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles hi grp)
    (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele prog(hi+length grp)nf 0 crest kinds fields res)trees->
  forall rho base X,
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi hi rho ds in
  let params:=HoleMonotonicity.consList ps base in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho in
  StoredLfpDatum.ParameterSat C M H datum psi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi params)X->
  SourceFramedReading.At env model phi target(hi+length grp)crest->StoredLfpDatum.level datum psi<>0->
  TupleTowers.BoundS C M(StoredLfpDatum.level datum psi)
    (TupleTowers.teleOfFields C M H cval env phi target(FlatTelescopeAccessibility.readFields(hi+length grp)fields)).
Proof.
  intros hi us ds grp c j cv np nf crest prog kinds fields res trees member ctor group frames stored unique levels count run deriv
    rho base X psi ps params target satisfied candidate typed positive.
  pose proof(SourceStoredNestedDomains.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata normal
    hi us ds grp c j cv np nf crest prog kinds fields res trees group frames stored unique levels count run deriv
    rho base X satisfied candidate typed)as domains.
  eapply(TelescopeDomainReading.bound C M H);[exact domains|].
  apply(StoredFieldsTyping.bound C M H datum _ _ _ _ positive).
  exact(StoredLfpDatum.fields_graded C M H datum cval clause psi params satisfied positive X candidate c member j ctor).
Qed.
End Fields.
End SourceStoredNestedBounds.
Print Assumptions SourceStoredNestedBounds.constructor.
