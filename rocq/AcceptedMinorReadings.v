(** Actual accepted constructor checks and recorded positivity data supply
    both atomic domain and result-index reading bridges used by the minor
    model. All original telescope shapes, return guards, closedness and
    class-declared specialization are recovered from their executed runs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono HoleMono FlatTeleAcc
  FieldWalkFacts FlatBlockAccess CtorDataExtraction CtorCheckFacts BlockHoleFacts FlatConstructorInstall
  FormerReplacementReading ConstructorFieldDomains ConstructorResultAgreement NormalTelescopeDomains CrestReading.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedMinorReadings.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono ConstructorFieldWalk.
Lemma strip_split:forall np nf e ds leaf,InductiveBlocks.stripPis(np+nf)e=Some(ds,leaf)->
  exists ps body fs,InductiveBlocks.stripPis np e=Some(ps,body) /\ InductiveBlocks.stripPis nf body=Some(fs,leaf).
Proof.
  induction np;intros nf e ds leaf hs.
  - exists[],e,ds;auto.
  - destruct e;try discriminate;cbn[Nat.add InductiveBlocks.stripPis]in hs.
    destruct(InductiveBlocks.stripPis(np+nf)e2)as[[bs tail]|]eqn:ht;try discriminate;inversion hs;subst ds tail.
    destruct(IHnp nf e2 bs leaf ht)as[ps[body[fs[hp hf]]]];exists(e1::ps),body,fs;split;[cbn[InductiveBlocks.stripPis];rewrite hp;reflexivity|exact hf].
Qed.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Theorem readings:forall p0 cvs find holes,blockNestCtx p0 cvs find=ret(ctx,holes)->
  forall env0 cv nf former name member ni sort prop large out sorts d recorded,
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)name=Some member->
  checkSumCtor ops env0 env name(ctxLps ctx)(ctxNumParams ctx)ni sort prop large cv nf former=ret(out,sorts)->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d->
  forall classenv p tys rd ms cls x,classCtorOf ops classenv p tys rd ms cls(cv,nf)=ret x->
  majorMember(nth cls ms defaultMajor)=Some member->
  length(majorArgs(nth cls ms defaultMajor))=ctxNumParams ctx->
  forall dep source target,
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)source->
  Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->TypeAt cval env phi source(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall a,In a(majorArgs(nth cls ms defaultMajor))->Scoped dep a)->
  map(fun a=>interp cval env phi target(readAt dep a))(majorArgs(nth cls ms defaultMajor))=
    map(fun a=>interp cval env phi source(readAt(hiAt ctx 0)a))(ctxParams ctx)->
  Scoped dep(ctorDeclared x) /\ ctorNumFields x=length(FlatBlockAccessibility.datumNormals d) /\
  forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  NormalTelescopeDomains.TypedReads cval env phi source target(FlatBlockAccessibility.normalFields ctx d)
    (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs)) /\
  forall xs,length xs=ctorNumFields x->
  map(fun a=>interp cval env phi(HoleMonotonicity.consList xs target)(readAt(dep+ctorNumFields x)a))
    (skipn(ctxNumParams ctx)(getAppArgs res))=
  map(interp cval env phi(HoleMonotonicity.consList xs source))(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros p0 cvs find holes hb env0 cv nf former name member ni sort prop large out sorts d recorded
    hu hm hc hdata classenv p tys rd ms cls x hclass hmember hargslen dep source target hformer hscope htyped hargs hparams.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hb)as[h1[h2[h3[hlen hholes]]]].
  pose proof(BlockHoleFacts.blockNestCtx_images_closed _ _ _ _ _ hb)as himages.
  destruct(BlockHoleFacts.nestHoles_vars ctx holes hholes)as[hholeslen hvars].
  assert(hmb:member<length(ctxNames ctx)).
  { apply InductiveBlocks.findNameIdx_sound in hm;apply nth_error_Some;rewrite hm;discriminate. }
  destruct(hvars member hmb)as[holety hhole].
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)as[he[hchecked hex]].
  destruct hex as[ds[leaf[ps[body[qs[tail[vs[rest[hs[hh[har[hprefix hmore]]]]]]]]]]]].
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hchecked)as[hfree hbound].
  destruct(strip_split _ _ _ _ _ hs)as[pds[pbody[fds[hp hf]]]].
  destruct hdata as[[hdr hguards][hn[hrecord[ty[su[hcrest hchecks]]]]]];cbn[fst snd]in hn,hcrest.
  rewrite hu,BlockHoleFacts.instantiateLevels_identity in hcrest.
  destruct(ConstructorFieldDomains.own_declared _ _ _ _ _ _ _ _ _ _ hclass hmember)as[hdecl hcount];cbn[fst snd]in hdecl,hcount.
  destruct(fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ hdr)as[_[_ hnlen]].
  assert(hraw:Scoped dep(ctorDeclared x)).
  { apply(ConstructorCrestReading.instPisWith_scoped _ (cv_type cv)(ctorDeclared x)dep hargs);[lia|exact hbound|exact hdecl]. }
  split;[exact hraw|split;[lia|]].
  intros fvs res hopen;split.
  - eapply(ConstructorFieldDomains.declared_domains C M H cval env phi ops ctx[]whnf_reading
      (ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type cv)(FlatBlockAccessibility.datumCrest d)(hiAt ctx 0)source
      ltac:(lia)hformer himages hfree hbound hcrest hscope htyped pds pbody nf fds leaf
      (FlatBlockAccessibility.datumKinds d)(FlatBlockAccessibility.datumInputs d)(FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d))
      with(args:=majorArgs(nth cls ms defaultMajor))(declared:=ctorDeclared x)(opened:=res).
    + rewrite hlen;exact hp.
    + exact hf.
    + rewrite <-hn;exact hdr.
    + rewrite hlen;exact hargslen.
    + exact hargs.
    + exact hdecl.
    + rewrite <-hcount;exact hopen.
    + exact hparams.
  - intros xs hx.
    change(map(fun a=>interp cval env phi(HoleMonotonicity.consList xs target)(readAt(dep+ctorNumFields x)a))
      (skipn(ctxNumParams ctx)(getAppArgs res))=
      map(interp cval env phi(HoleMonotonicity.consList xs source))
        (map(readAt(hiAt ctx 0+FlatBlockAccessibility.datumN d))(getAppArgs(FlatBlockAccessibility.datumResult d)))).
    rewrite map_map,hn,hcount,<-hlen.
    eapply(ConstructorResultAgreement.indices cval env phi ops ctx[](ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes
      (cv_type cv)(FlatBlockAccessibility.datumCrest d)(hiAt ctx 0)source nf name member holety ds leaf
      (FlatBlockAccessibility.datumKinds d)(FlatBlockAccessibility.datumInputs d)(FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d)
      ltac:(lia)hformer himages hfree hbound hm)
      with(args:=majorArgs(nth cls ms defaultMajor))(declared:=ctorDeclared x)(opened:=res).
    + rewrite hlen;exact hhole.
    + rewrite hlen;exact hs.
    + exact hh.
    + rewrite hlen;exact hprefix.
    + exact hcrest.
    + exact hscope.
    + rewrite <-hn;exact hdr.
    + rewrite hlen;exact hargslen.
    + exact hargs.
    + exact hdecl.
    + rewrite <-hcount;exact hopen.
    + exact hparams.
    + lia.
Qed.
End Accepted.
End AcceptedMinorReadings.
Print Assumptions AcceptedMinorReadings.readings.
