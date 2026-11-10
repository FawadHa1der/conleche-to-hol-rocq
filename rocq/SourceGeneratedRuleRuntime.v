(** Generated RHS induction hypotheses are the graph's guarded recursive
    calls. Domain/path facts come from the actual retained datum; the later
    recursor-name reading is the atomic named-assignment bridge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc U4Slots FlatBlockAccess IndexedCtor RecursiveMinor
  FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RestoredFieldPaths
  RecursiveImageFrames RecursivePathCount GeneratedSlotList GeneratedMinorReading GeneratedSlotReading RecursiveSlotModel FlatRecursor TupleTower
  GeneratedPrefixReading BlockParameterValues CtorReturn FieldInvariants FieldWalkFacts FlatFieldTelescope GeneratedRuleSlotReading GrowingSlotReading GeneratedMinorSlotReading GeneratedMinorResolution GeneratedLambdaReading EnvironmentGrowth CurriedIndexRecursor RecursiveHypothesis GeneratedRuleValues.
From ConLeche Require Import SourceClaims SourceFrame SourceFramedReading SourceGrowingSlotReading SourceFieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneratedRuleRuntime.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RestoredFieldPaths.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(cval':Name->(Name->nat)->V)(env':Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation cval:=(em_cval model).
Hypothesis growth:EnvironmentGrowth.Grows env cval env' cval'.
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Lemma normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf.
Proof. intros dep e nf hf hr;exact(proj1(normal dep e nf hr hf)). Qed.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem runtime_row:forall m j d xs,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  forall g recOf rlvls x dep fvs res ws l row s f values base name levels ps rec r,
  nth_error(GeneratedSlotList.rows x)l=Some row->GeneratedSlotList.Matches ctx ids d row s->
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  ctorNumFields x=length(FlatBlockAccessibility.datumNormals d)->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->GeneratedMinorResolution.Resolves env(ctorWalked x)->
  ClosedImages f->SafeImages(hiAt ctx 0)dep f->
  FreeVariableReplacementReading.FreeImageLaw cval env phi f(hiAt ctx 0)dep(frame carrier)(HoleMonotonicity.consList values base)->
  length values=dep->
  f(ctxNumParams ctx+RecursiveMinor.slotTarget s)=Some(mkAppN(EConst name levels)ps)->
  majorNumParams(nth(fst(snd row))(genClasses g)defaultMajor)=length ps->recOf(fst(snd row))=Some r->
  length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  interp cval' env' phi(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base))
    (readAt(dep+ctorNumFields x)(mkAppN(EConst r rlvls)(GeneratedLambdaReading.prefixVars g dep)))=
    CurriedIndexRecursor.value C M H cval env phi u ids params carrier rec(RecursiveMinor.slotTarget s)->
  exists ih,GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws(GeneratedLambdaReading.prefixVars g dep)dep(RecursiveMinor.slotIndex s)=Some(Some ih) /\
    interp cval' env' phi(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base))(readAt(dep+ctorNumFields x)ih)=
      RecursiveMinor.slotValue C M H cval env phi ctx w u ids params data xs
        (P.graph C rec(RecursiveHypothesis.pred C M H cval env phi ctx w u ids params data(m,(j,xs))))s.
Proof.
  intros m j d xs hm hd hx g recOf rlvls x dep fvs res ws l row s f values base name levels ps rec r
    hr hs hopen hcount hwalk hws hresolved hc hsafe hlaw hvalues hroot hnp hrec hparams hparams_open hread.
  assert(hprefix:Scoped(dep+ctorNumFields x)(mkAppN(EConst r rlvls)(GeneratedLambdaReading.prefixVars g dep))).
  { destruct(GeneratedRuleValues.prefix_scoped g dep r rlvls hparams hparams_open)as[ha hb];split;lia. }
  assert(hin:In d(data m))by(eapply nth_error_In;exact hd).
  destruct(checked m hm d hin)as[hder hguards].
  destruct(SourceFieldInvariants.fields_scoped ops env normal_frame ctx[]_ _ _ _ _ _ _ hder(proj1(annotated m hm d hin)))as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hder)as[_[_ hn]].
  rewrite <-hn in hleaf.
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ hopen))as hvlen.
  pose proof(openPisAtFvars_openers _ _ _ _ _ hopen)as hopeners.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hx)as hxlen.
  unfold FlatBlockAccessibility.normalFields in hxlen;rewrite ConstructorFieldInvariants.readFields_length in hxlen.
  assert(hidx:RecursiveMinor.slotIndex s<length fvs).
  { destruct hs as[hi[[hk[ht[hnf hp]]][hbound hlen]]];rewrite hvlen,hcount;apply nth_error_Some;rewrite hnf;discriminate. }
  destruct(GeneratedMinorSlotReading.runtime_images cval env phi fvs(hiAt ctx 0)dep f(frame carrier)(HoleMonotonicity.consList values base)
    hopeners hc hsafe hlaw xs(RecursiveMinor.slotIndex s)[]ltac:(lia)ltac:(lia))as[hclosed[hsafe' hlaw']].
  cbn[HoleMonotonicity.consList length]in hsafe',hlaw';rewrite Nat.add_0_r in hsafe',hlaw';
    replace(length xs)with(ctorNumFields x)in hsafe',hlaw' by lia.
  pose proof(GeneratedRuleSlotReading.actual_value g recOf rlvls x dep fvs ws ctx ids d l row s f r
    (GeneratedLambdaReading.prefixVars g dep)hr hs hfields hleaf hc ltac:(lia)hopeners hwalk hws hrec)as hactual.
  eexists;split;[exact hactual|];cbn zeta.
  rewrite hnp.
  eapply SourceGrowingSlotReading.value_read with(ops:=ops)(model:=model)(d:=d)(m:=m)(j:=j)(name:=name)(us:=levels)(ps:=ps);
    try exact growth;try eassumption.
  - exact(proj1(proj2 hs)).
  - apply(GeneratedRuleSlotReading.restored_row_resolves env x dep fvs ws ctx d f(RecursiveMinor.slotIndex s)(RecursiveMinor.slotNormal s)
      hfields hleaf hc ltac:(lia)hopeners hwalk hws hresolved).
    exact(proj1(proj2(proj2(proj1(proj2 hs))))).
  - rewrite RecursivePathCount.imagesAfter_below;[exact hroot|destruct hs as[_[_[ht _]]];unfold hiAt;lia].
  - destruct(proj2(openPisAtFvars_vars _ _ _ _ _ hopen)(RecursiveMinor.slotIndex s)(nth(RecursiveMinor.slotIndex s)fvs defaultExpr)
      ltac:(apply nth_error_nth';exact hidx))as[ty ->];split;cbn[fvarRange bvarBound];lia.
  - unfold RecursiveSlotModel.field;replace(dep+ctorNumFields x)with(dep+ctorNumFields x+length([]:list V))by (cbn[length];lia).
    exact(GeneratedMinorSlotReading.opener_value C M H cval' env' phi _ _ _ _ _ hopen(RecursiveMinor.slotIndex s)xs[](HoleMonotonicity.consList values base)ltac:(lia)ltac:(lia)).
Qed.
End Reading.
End SourceGeneratedRuleRuntime.
Print Assumptions SourceGeneratedRuleRuntime.runtime_row.
