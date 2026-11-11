(** Recover a fitted raw and retained constructor payload from an actual
    saturated structure former in the final installed block model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  NestedPassFacts NestedConstructorConstruction NestedFinalReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  NestedConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading SourceSignedFoundation SourceStoredFoundation SourceFoundation
  SourceKnot NestedSemanticData NestedStructurePresentation NestedStoredValueFrames NestedStoredFields NestedRootData NestedDataRows
  StoredLfpDatum SourceNestedBlockAccessibility SourceNestedRawPayload Tuple.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStructurePayload.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Section Payload.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation indexRows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result))out(em_cval final).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(NestedSemanticData.table dss).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Variable prior:SourceSignedFoundation.State C M H env old.
Local Definition old_installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Hypothesis verified:verifiedChecks mode=true.

Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition current phi:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result phi mode fuel verified.
Local Definition infer:=SourceServices.infer env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition sort:=SourceServices.sort env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition normal phi:=SourceKnot.whnf_sound env1 first phi(CoreKnot.pureKnot mode fuel)(current phi).
Local Definition equal:=SourceServices.defeq env1 first(CoreKnot.pureKnot mode fuel)current.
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
  { eapply NestedFinalReadings.final_former_read with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  rewrite hread in hty,hmem.
  assert(hplen:length ps=length(pds m)).
  { unfold AcceptedMotiveRange.parameters;rewrite(UnitlikeIndexShape.parameters_length ops env env1 rawp p isRec cvs ctx holes block_run context_run m hm);exact hps. }
  destruct(NestedStructurePresentation.presentation C M H env old mode fuel sourceNp decl rawp q out result
    shape prior verified TupleExt OccChoice TreeMeta psi base m ps hm hidx hplen hty major hmem)
    as[hpf[sat[j[xs[[hj[storedfit hindex]]hinject]]]]].
  assert(hfit:HoleMonotonicity.SpineFit cval env1 psi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)ps).
  { eapply(SourceStructureParameters.constructor_fit C M H env env1 old first psi ops rawp p isRec cvs ctx holes
      block_run context_run growth(types0 psi)(equal psi)(types1 psi)m former hcv _ _ _ _ _ _ cv nf cv sorts hcheck base ps).
    unfold AcceptedMotiveRange.parameters in hpf;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv)in hpf;exact hpf. }
  assert(hin:In(cv,nf)(concat ctors)).
  { apply in_concat;exists[(cv,nf)];split;[exact(nth_error_In _ _ hcs)|left;reflexivity]. }
  destruct(NestedDataRows.forward _ _ _ _ _ alignment m[(cv,nf)]hcs)as[row[selectedRow group]].
  inversion group as[|ca d cs ds matched tail];subst ca cs.
  inversion tail;subst ds;clear tail;subst row.
  assert(hdata:nth m dss[]=[d])by(exact(nth_error_nth _ _ []selectedRow)).
  change(j<length(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m dss[])m))in hj.
  unfold SourceNestedBlockAccessibility.fields in hj;rewrite hdata in hj;cbn[map length]in hj.
  assert(zero:j=0)by lia;subst j.
  assert(retained:HoleMonotonicity.SpineFit cval env1 psi
    (CurriedConstructorInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))
    (nth 0(FlatBlockAccessibility.fields ctx data m)[])xs).
  { rewrite NestedSemanticData.fields.
    exact(eq_ind _ (fun frame=>HoleMonotonicity.SpineFit cval env1 psi frame
      (nth 0(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m dss[])m)[])xs)
      storedfit _ (NestedStoredValueFrames.frame C M H env old mode fuel decl rawp q out result TupleExt psi(HoleMonotonicity.consList ps base))). }
  pose proof retained as hnormal;rewrite NestedSemanticData.fields in hnormal.
  unfold SourceNestedBlockAccessibility.fields in hnormal;rewrite hdata in hnormal;cbn[map nth]in hnormal.
  change(major=IndexedConstructors.injection C M(w psi)0 xs)in hinject.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)
    as[heq[hchecked[bs[leaf[pfvs[ptail[tfvs[ttail[fvs[rest[hstrip more]]]]]]]]]]].
  destruct(AcceptedMinorReadings.strip_split _ _ _ _ _ hstrip)as[rawps[rawbody[rawfields[hrawps hrawfields]]]].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)as hcanon.
  rewrite hrawps in hcanon;inversion hcanon;subst rawps.
  assert(applications:FormerReplacementReading.FormerApplications cval env1 psi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))).
  { eapply NestedFinalReadings.former_apps with(sourceNp:=sourceNp)(decl:=decl)(cv:=cv)(nf:=nf);eassumption. }
  assert(typed:SourceFramedReading.At env1 first psi
    (CurriedConstructorInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))
    (hiAt ctx 0)(NestedRootData.crest d)).
  { eapply NestedStoredFields.reading with(sourceNp:=sourceNp)(decl:=decl)(m:=m);try first[eassumption|exact old_installed].
    - apply(Tuples.lfpTuple_mem C M H).
    - change(In d(nth m dss[]));rewrite hdata;left;reflexivity. }
  assert(hrawfit:HoleMonotonicity.SpineFit cval env1 psi(HoleMonotonicity.consList ps base)rawfields xs).
  { refine(SourceNestedRawPayload.fit C M H env1 first psi ops ctx(u psi)ids base ps
      (CurriedConstructorInstallation.carrierAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))(normal psi)
      p cvs holes context_run hps cv nf d hchecked _ matched typed applications _ rawbody rawfields leaf hrawps hrawfields xs hnormal).
    eapply NestedFinalReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  exists xs,rawbody,rawfields,leaf.
  exact(conj hfit(conj retained(conj hrawps(conj hrawfields(conj hrawfit hinject))))).
Qed.
End Payload.
End NestedStructurePayload.
Print Assumptions NestedStructurePayload.presentation.
