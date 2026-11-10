(** Actual successful large-Prop constructor checking and recorded
    positivity data at every zero payload establish the singleton decoder's retained-field
    condition. The checked constructor's own parameter telescope supplies
    source contexts; no caller-provided field determination, field typing,
    or index recovery conclusion is accepted. The source service and crest
    reading interfaces remain explicit. Every normalization is used at the
    actual satisfied annotated context; no global WhnfTypeReading premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldInvariants
  FieldWalkFacts FlatBlockAccess CtorDataExtraction CtorCheckFacts BlockHoleFacts FlatConstructorInstall
  FormerReplacementReading ConstructorFieldDomains NormalTelescopeDomains CrestReading AcceptedMinorReadings
  SourceDeclaration SourceClaims SourceFrame SourceContext SourceConstants ParameterComparison
  SpecializedTelescopeDomains OpenTelescopeContext CheckedSingletonDomains IndexedSingletonFields
  SingletonIndexTransport SingletonDomainTransport CheckedZeroDomains SourceConstructorDomains SourceFramedReading SourceFlatReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSingletonFields.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ConstructorFieldWalk.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall phi d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall phi d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem determines:forall phi,(forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf)->
  forall p0 cvs find holes,blockNestCtx p0 cvs find=ret(ctx,holes)->
  forall env0 cv nf former name member ni resSort isProp out sorts d recorded,
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)name=Some member->
  checkSumCtor ops env0 env name(ctxLps ctx)(ctxNumParams ctx)ni resSort isProp true cv nf former=ret(out,sorts)->
  Level_eval phi resSort=0->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d->
  forall pds pbody source base pvals,
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,pbody)->
  HoleMonotonicity.SpineFit cval env phi base pds pvals->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)source->
  SourceFramedReading.At env model phi source(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  map(fun a=>interp cval env phi source(readAt(hiAt ctx 0)a))(ctxParams ctx)=pvals->
  IndexedSingletonFields.Determines C M H cval env phi source(FlatBlockAccessibility.normalFields ctx d)(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros phi hwh p0 cvs find holes hb env0 cv nf former name member ni resSort isProp out sorts d recorded
    hu hm hc hzero hdata pds pbody source base pvals hpds hpfit hformer htyped hparams.
  pose proof(SourceFramedReading.scope _ _(SourceFlatReading.at_frame env model phi source _ _ htyped))as hscope.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hb)as[h1[h2[h3[hlen hholes]]]].
  pose proof(BlockHoleFacts.blockNestCtx_images_closed _ _ _ _ _ hb)as himages.
  destruct(BlockHoleFacts.nestHoles_vars ctx holes hholes)as[hholeslen hvars].
  assert(hmb:member<length(ctxNames ctx)).
  { apply InductiveBlocks.findNameIdx_sound in hm;apply nth_error_Some;rewrite hm;discriminate. }
  destruct(hvars member hmb)as[holety hhole].
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)as[he[hchecked hex]].
  destruct hex as[ds[leaf[ps[body[qs[tail[vs[rest[hs[hh[har[hprefix hmore]]]]]]]]]]]].
  destruct hmore as[hps[hqs[hcmp[hvs[hret[hresolve[hiresolve hfields]]]]]]].
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hchecked)as[hfree hbound].
  destruct(SourceDeclaration.checked_scope _ _ _ hchecked)as[hlps[hno hbound']].
  destruct(AcceptedMinorReadings.strip_split _ _ _ _ _ hs)as[pds'[pbody'[fds[hp hf]]]].
  rewrite hpds in hp;inversion hp;subst pds' pbody'.
  destruct hdata as[[hdr hguards][hn[hrecord[ty[su[hcrest hchecks]]]]]];cbn[fst snd]in hn,hcrest.
  rewrite hu,BlockHoleFacts.instantiateLevels_identity in hcrest.
  destruct(fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ hdr)as[_[_ hnlen]].
  assert(hsrc:Scoped 0(cv_type cv))by(split;lia).
  pose proof(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hps hsrc pds pbody hpds)as hdomains.
  rewrite SpecializedTelescopeDomains.closeFields_no_free in hdomains
    by(apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ hpds);destruct hsrc;lia).
  assert(hpfit':HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0(map fvarTypeD ps))pvals)
    by(rewrite hdomains;exact hpfit).
  pose proof(ParameterComparison.closed_framed env model phi(cv_type cv)hno hbound
    (SourceDeclaration.closed_type_sound env model ops(fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hchecked phi))as hframed.
  destruct(OpenTelescopeContext.residual cval env phi _ _ _ _ _ hps [] base hframed I pvals hpfit')as[gamma[hframe hsat]].
  cbn[Nat.add]in hframe.
  pose proof(CheckedZeroDomains.determines C M H env model phi ops(infer phi)(sort phi)
    nf body(ctxNumParams ctx)vs rest gamma _ (skipn(ctxNumParams ctx)(getAppArgs rest))resSort sorts isProp hvs hframe hsat hfields hzero)as hdet.
  destruct(openPisAtFvars_vars _ _ _ _ _ hps)as[hplen hpvars].
  destruct(openPisAtFvars_vars _ _ _ _ _ hvs)as[hvlen hvvars].
  assert(hparamslen:length pvals=ctxNumParams ctx).
  { pose proof(IndexedSingletonFields.fit_length C M H cval env phi _ _ _ hpfit')as heq.
    rewrite ConstructorFieldInvariants.readFields_length,length_map,hplen in heq;exact heq. }
  assert(hpscope:forall a,In a ps->Scoped(ctxNumParams ctx)a).
  { intros a ha;apply In_nth_error in ha as[i hi];destruct(hpvars i a hi)as[t ht];subst a;unfold Scoped;cbn[fvarRange bvarBound Nat.add].
    assert(i<length ps)by(apply nth_error_Some;rewrite hi;discriminate);split;lia. }
  assert(hreads:NormalTelescopeDomains.TypedReads cval env phi source(HoleMonotonicity.consList pvals base)
    (FlatBlockAccessibility.normalFields ctx d)(FlatTelescopeAccessibility.readFields(ctxNumParams ctx)(map fvarTypeD vs))).
  { eapply(SourceConstructorDomains.declared_domains C M H env model phi ops ctx[]hwh
      (ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type cv)(FlatBlockAccessibility.datumCrest d)(hiAt ctx 0)source
      ltac:(lia)hformer himages hfree hbound hcrest htyped pds pbody nf fds leaf
      (FlatBlockAccessibility.datumKinds d)(FlatBlockAccessibility.datumInputs d)(FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d))
      with(args:=ps)(declared:=body)(opened:=rest).
    - rewrite hlen;exact hpds.
    - exact hf.
    - rewrite <-hn;exact hdr.
    - lia.
    - exact hpscope.
    - exact(OpenTelescopeContext.substitution _ _ _ _ _ hps).
    - exact hvs.
    - change(map(fun a=>interp cval env phi(HoleMonotonicity.consList pvals base)(readAt(ctxNumParams ctx)a))ps=
        map(fun a=>interp cval env phi source(readAt(hiAt ctx 0)a))(ctxParams ctx)).
      rewrite hparams;exact(OpenTelescopeContext.values cval env phi _ _ _ _ _ hps pvals base hparamslen). }
  eapply SingletonDomainTransport.determines;[|exact hreads|exact hdet|].
  - unfold FlatBlockAccessibility.normalFields;rewrite !ConstructorFieldInvariants.readFields_length,length_map,hvlen;lia.
  - intros i hi hin;unfold FlatBlockAccessibility.normalFields in hi,hin.
    rewrite ConstructorFieldInvariants.readFields_length in hi,hin.
    unfold FlatBlockAccessibility.resultIndices,FlatBlockAccessibility.normalFields;rewrite ConstructorFieldInvariants.readFields_length,hn.
    eapply SingletonIndexTransport.checked_to_retained with(cty:=cv_type cv)(pfvs:=ps)(ptail:=body)(fvs:=vs)(opened:=rest)
      (c:=name)(m:=member)(ty:=holety)(fs:=ds)(body:=leaf)(ops:=ops)(env:=env)(ctx:=ctx)(prog:=[])
      (kinds:=FlatBlockAccessibility.datumKinds d)(ads:=FlatBlockAccessibility.datumInputs d)(nds:=FlatBlockAccessibility.datumNormals d).
    + exact hfree.
    + exact hbound.
    + rewrite hlen;exact hps.
    + rewrite hlen;exact hvs.
    + exact hm.
    + rewrite hlen;exact hhole.
    + rewrite hlen;exact hs.
    + exact hh.
    + rewrite hlen;exact hprefix.
    + exact hcrest.
    + exact hscope.
    + rewrite <-hn;exact hdr.
    + lia.
    + rewrite hlen;exact hin.
Qed.
End Accepted.
End SourceSingletonFields.
Print Assumptions SourceSingletonFields.determines.
