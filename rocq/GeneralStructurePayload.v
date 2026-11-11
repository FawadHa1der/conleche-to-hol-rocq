(** Recover a fitted raw and retained constructor payload from an actual
    saturated structure former in the final installed block model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  SourceFlatPassWitness GeneralBlockConstruction GeneralBlockReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  GeneralConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading GeneralBlockProjection.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStructurePayload.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Section Payload.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation indexRows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis old_installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis resolution:SourceInstalledResolution.Holds env.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition infer:=GeneralBlockConstruction.infer_first C M H env old ops rawp q out result.
Local Definition sort:=GeneralBlockConstruction.sort_first C M H env old ops rawp q out result.
Local Definition normal:=GeneralBlockConstruction.normal_first C M H env old ops rawp q out result.
Local Definition equal:=GeneralBlockConstruction.equal_first C M H env old ops rawp q out result.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old old_installed phi fuel mode verified.
Local Definition types0 phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Local Definition types1 phi cv hc rho:=SourceDeclaration.closed_type_sound env1 first ops
  (fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hc phi rho.
Theorem presentation:forall m name former cv nf sorts,
  nth_error(ctxNames ctx)m=Some name->nth_error cvs m=Some former->nth_error ctors m=Some[(cv,nf)]->
  ids m=[]->
  checkSumCtor ops env1 env1 name(ctxLps ctx)(ctxNumParams ctx)0(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)cv nf former=ret(cv,sorts)->
  forall phi us ps major,length us=length(ctxLps ctx)->length ps=ctxNumParams ctx->
  IsTy(SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi name us)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi name us)ps->
  let psi:=UniverseCompare.substFn phi(ctxLps ctx)us in
  exists payload rawbody rawfields leaf,
    HoleMonotonicity.SpineFit cval env1 psi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)ps /\
    HoleMonotonicity.SpineFit cval env1 psi
      (CurriedConstructorInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))
      (nth 0(FlatBlockAccessibility.fields ctx data m)[])payload /\
    InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(FormerCheckFacts.parameters(ctxNumParams ctx)cv,rawbody) /\
    InductiveBlocks.stripPis nf rawbody=Some(rawfields,leaf) /\
    HoleMonotonicity.SpineFit cval env1 psi(HoleMonotonicity.consList ps base)rawfields payload /\
    major=IndexedConstructors.injection C M(w psi)0 payload.
Proof.
  intros m name former cv nf sorts hname hcv hcs hidx hcheck phi us ps major hus hps hty hmem psi.
  assert(hm:m<k)by(apply nth_error_Some;rewrite hname;discriminate).
  assert(hread:SourceProjectionTypes.head(em_cval final)out phi name us=
    CurriedFormerInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base(pds m)m).
  { eapply GeneralBlockReadings.final_former_read with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  rewrite hread in hty,hmem.
  assert(hplen:length ps=length(pds m)).
  { unfold AcceptedMotiveRange.parameters;rewrite(UnitlikeIndexShape.parameters_length ops env env1 rawp p isRec cvs ctx holes block_run context_run m hm);exact hps. }
  destruct(SourceStructureFormer.saturated C M H cval env1 psi ctx(w psi)(u psi)ids data base(pds m)m ps hidx hplen hty major hmem)
    as[hpf hcarrier].
  assert(hfit:HoleMonotonicity.SpineFit cval env1 psi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)ps).
  { eapply(SourceStructureParameters.constructor_fit C M H env env1 old first psi ops rawp p isRec cvs ctx holes
      block_run context_run growth(types0 psi)(equal psi)(types1 psi)m former hcv _ _ _ _ _ _ cv nf cv sorts hcheck base ps).
    unfold AcceptedMotiveRange.parameters in hpf;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv)in hpf;exact hpf. }
  assert(hin:In(cv,nf)(concat ctors)).
  { apply in_concat;exists[(cv,nf)];split;[exact(nth_error_In _ _ hcs)|left;reflexivity]. }
  assert(annotated:forall r,r<k->forall d,In d(data r)->SourceFramedReading.On env1 first psi
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)k(u psi)ids(HoleMonotonicity.consList ps base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { intros r hr d hd;eapply GeneralBlockReadings.annotated with(sourceNp:=sourceNp)(decl:=decl)(cv:=cv)(nf:=nf);eassumption. }
  assert(sized:forall r,r<k->forall d,In d(data r)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env1 psi(w psi)
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)k(u psi)ids(HoleMonotonicity.consList ps base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d))).
  { intros r hr d hd;eapply GeneralBlockReadings.sized with(sourceNp:=sourceNp)(decl:=decl)(cv:=cv)(nf:=nf);eassumption. }
  assert(checked:forall r,r<k->forall d,In d(data r)->FlatBlockAccessibility.DatumChecked ops env1 ctx d).
  { intros r hr d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment r d hd). }
  assert(arity:forall r name,nth_error(ctxNames ctx)r=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids r)).
  { eapply GeneralBlockReadings.arity with(decl:=decl);eassumption. }
  destruct(SourceCarrierShape.presentation C M H env1 first psi ops ctx(w psi)(u psi)ids(HoleMonotonicity.consList ps base)data
    (normal psi)checked annotated sized arity OccChoice TupleExt TreeMeta m(TupleTowers.tupW C M(u psi m)[])major hm
    ltac:(apply(MemberHoleFrames.indices_fit C M H cval env1 psi(u psi)ids(HoleMonotonicity.consList ps base)m[]);rewrite hidx;exact I)
    hcarrier)as[j[xs[[hj[hnormal hindex]]hinject]]].
  pose proof(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m[(cv,nf)]hcs)as hgroup.
  destruct(GeneralBlockProjection.singleton _ _ _ _ _ _ _ hgroup)as[recorded[d[hdata hmatch]]].
  change(data m=[d])in hdata.
  pose proof hnormal as retained.
  unfold FlatBlockAccessibility.fields in hj,hnormal;rewrite hdata in hj,hnormal;cbn[map length]in hj.
  assert(hj0:j=0)by lia;subst j;cbn[map nth]in hnormal.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)
    as[heq[hchecked[bs[leaf[pfvs[ptail[tfvs[ttail[fvs[rest[hstrip more]]]]]]]]]]].
  destruct(AcceptedMinorReadings.strip_split _ _ _ _ _ hstrip)as[rawps[rawbody[rawfields[hrawps hrawfields]]]].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)as hcanon.
  rewrite hrawps in hcanon;inversion hcanon;subst rawps.
  assert(applications:FormerReplacementReading.FormerApplications cval env1 psi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))).
  { eapply GeneralBlockReadings.former_apps with(sourceNp:=sourceNp)(decl:=decl)(cv:=cv)(nf:=nf);eassumption. }
  assert(hrawfit:HoleMonotonicity.SpineFit cval env1 psi(HoleMonotonicity.consList ps base)rawfields xs).
  { refine(SourceRawConstructorPayload.fit C M H env1 first psi ops ctx(w psi)(u psi)ids data base ps(normal psi)
      p cvs holes context_run hps cv nf recorded d hchecked _ hmatch _ applications _ rawbody rawfields leaf hrawps hrawfields xs hnormal).
    - eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption.
    - apply(annotated m hm d);rewrite hdata;left;reflexivity. }
  exists xs,rawbody,rawfields,leaf.
  exact(conj hfit(conj retained(conj hrawps(conj hrawfields(conj hrawfit hinject))))).
Qed.
End Payload.
End GeneralStructurePayload.
Print Assumptions GeneralStructurePayload.presentation.
