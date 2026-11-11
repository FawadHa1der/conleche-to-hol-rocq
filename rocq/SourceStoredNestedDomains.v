(** The full nested walk's retained constructor field domains equal the
    recorded LFP datum at the corresponding candidate tuple. Raw field
    readings, name permutation, level substitution and frozen/current
    environment transfer are all derived. The actual framed source
    constructor typing is kept explicit for the group-context theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity OpenTyping FlatTeleAcc HoleMono Tuple SourceFrame
  SourceClaims SourceFramedReading NestedPosDeriv StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerCoverage StoredContainerGroup StoredCanonicalDomains
  StoredGroupValues NestedGroupSubstitution NestedFrameDomains NestedSubstitutionReading SourceNestedFieldDomains StoredGroupValuation NestedFrozenDomains TelescopeDomainReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredNestedDomains.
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
  SourceFramedReading.At env model phi target(hi+length grp)crest->TelescopeDomainReading.Equal(interp cval env phi)
    (interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi)
    target(StoredLfpDatum.frame C M H datum psi params X)
    (FlatTelescopeAccessibility.readFields(hi+length grp)fields)(StoredLfpDatum.fields datum psi c j).
Proof.
  intros hi us ds grp c j cv np nf crest prog kinds fields res trees group frames stored unique levels count run deriv
    rho base X psi ps params target satisfied candidate typed.
  pose proof(StoredConstructorReading.names C M H datum env readings)as names.
  destruct(StoredCanonicalDomains.entry C M H env cval datum clause signature syntax c j cv np nf stored psi)
    as[a[rawfields[canon[free[type[rawcount[fieldcount fits]]]]]]].
  assert(bounded:bvarBound(cv_type cv)=0).
  { pose proof(proj1(SourceFrame.bounded_spec _ 0)(StoredConstructorReading.bounded C M H datum env c j cv np nf stored));lia. }
  assert(holes:length(map fst grp)<=length(NestedPositivity.grpHoles hi grp)).
  { unfold NestedPositivity.grpHoles,mapIdx;rewrite!length_map,length_combine,length_seq;lia. }
  assert(annotations:forall h,In h(ds++NestedPositivity.grpHoles hi grp)->bvarBound h=0).
  { intros h member;apply in_app_iff in member as[member|member].
    - exact(proj1(proj2(proj1(Forall_forall _ _)frames h member))).
    - unfold NestedPositivity.grpHoles,mapIdx in member;apply in_map_iff in member as[[i p][<- inside]];reflexivity. }
  assert(reading:readAt(length ds+length(StoredLfpDatum.names datum))a=
    InductiveBlocks.mkPis rawfields(mkAppN(EBVar(nf+(StoredLfpDatum.members datum-1-c)))(StoredLfpDatum.resultIndices datum psi c j))).
  { rewrite count,names;exact type. }
  destruct(NestedFrameDomains.fields cval env phi(em_cval_congr model)
    (StoredLfpDatum.names datum)(map fst grp)(cv_lparams cv)us ds(NestedPositivity.grpHoles hi grp)(cv_type cv)a rawfields
    (mkAppN(EBVar(nf+(StoredLfpDatum.members datum-1-c)))(StoredLfpDatum.resultIndices datum psi c j))
    (hi+length grp)target base unique levels(StoredContainerGroup.complete _ _ _ _ _ _ group)holes
    (StoredConstructorReading.closed C M H datum env c j cv np nf stored)bounded
    ltac:(rewrite count;exact canon)free reading annotations)as[actual[raw[tail[actualrun[strip equal]]]]].
  rewrite run in actualrun;inversion actualrun;subst actual.
  assert(frame:NestedFrameDomains.sourceFrame cval env phi ds
    (NestedGroupSubstitution.reorder(StoredLfpDatum.names datum)(map fst grp)(NestedPositivity.grpHoles hi grp))
      (hi+length grp)target base=StoredLfpDatum.frame C M H datum psi params X).
  { apply StoredGroupValuation.frame;[exact(StoredContainerCoverage.names_unique env ctx datum metadata)|exact names|
      intro n;apply(StoredContainerGroup.complete _ _ _ _ _ _ group)|exact frames]. }
  pose proof(SourceNestedFieldDomains.reading C M H env model phi ops ctx normal _ _ deriv)as walk.
  cbn[SourceNestedFieldDomains.Domains]in walk;rewrite Nat.add_0_r in walk;rewrite rawcount in strip.
  eapply TelescopeDomainReading.transitive;[exact(walk raw tail strip target typed)|].
  eapply TelescopeDomainReading.transitive;[exact equal|].
  rewrite frame.
  eapply TelescopeDomainReading.transitive;[exact(NestedFrozenDomains.canonical(StoredLfpDatum.frozenEnv datum)(StoredLfpDatum.frozenValues datum)env cval
    (StoredFormerSyntax.frozen env cval datum syntax)a(np+StoredLfpDatum.members datum)rawfields
    (mkAppN(EBVar(nf+(StoredLfpDatum.members datum-1-c)))(StoredLfpDatum.resultIndices datum psi c j))
    (StoredConstructorReading.canonical_resolved C M H datum env c j cv np nf stored a canon)type psi _)|].
  apply(fits base ps X);[unfold ps,NestedSubstitutionReading.readValues;rewrite length_map;exact count|exact satisfied|exact candidate].
Qed.
End Fields.
End SourceStoredNestedDomains.
Print Assumptions SourceStoredNestedDomains.constructor.
