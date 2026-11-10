(** The actual stored generated RHS denotes the constructed graph step.
    Prefix and field fits come from executed recursor/constructor checks
    and growth; the complete IH list comes from actual installed names.
    Scope of the original generated prefix remains explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FlatBlockAccess RecursiveMinor
  BlockPrefixPositions DeclaredValueLevels FrozenBlockRecursor FrozenRecursorInvariance
  RecursorNameSelection GeneratedRecursorLevels GeneratedLambdaReading GeneratedPrefixReading SourceInstalledRecursorReading GeneratedRuleValues SourceGeneratedRuleRuntime GeneratedIHReading GeneratedSlotModel GeneratedMinorScopes
  BlockHoleFacts BlockParameterValues PrefixRestoration FormerReplacementReading ClassOwnMetadata BlockPrefixBindings
  RestoredTelescopeSyntax RestoredTelescopeReading IndexedCtor HoleFrame RecursiveHypothesis FlatRecursorValue CurriedIndexRecursor GeneratedMinorResolution EnvironmentGrowth CtorReturn FieldInvariants FreeReplacementReading GeneratedSlotList SourceInstalledRuleHypotheses GeneratedRuleApplication GeneratedRuleDomains AcceptedMinorFrames MinorDeclarationSupport MinorSlotFacts ClassCtorFacts
  CtorDataExtraction NormalTelescopeDomains ClassMajorFacts ClassFieldBounds U4Slots FieldWalkFacts.
From ConLeche Require Import SourceClaims SourceFrame SourceFramedReading SourceFieldInvariants SourceMinorFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledRuleRHS.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env1 env2 env3:Env)(model1:EnvModel env1)(model2:EnvModel env2)(model3:EnvModel env3)
  (ops:CheckerOps)(p:InductiveBlocks.BlockShape)(block:list ConstantInfo)(ctx:NestCtx)(g:ClassGen)
  (pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)(dss:list(list FlatBlockAccessibility.CtorDatum))
  (base:nat->V)(ctors:list(list(ConstantVal*nat)))(slots:nat->nat->list RecursiveMinor.Slot)
  (classes:list nat)(gens:list ConstantVal)(envR:Env)(out:list(ConstantVal*(TargetMajor*list Expr))).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation cval2:=(em_cval model2).
Local Abbreviation cval3:=(em_cval model3).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Local Abbreviation ks:=(GeneratedRecursorLevels.params p).
Definition value phi m:=FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
  (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
  (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m.
Definition info i(entry:ConstantVal*(TargetMajor*list Expr)):=CIRec(fst entry)(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
  (tgtStoredRules(Env_find env2)(fst entry)(InductiveBlocks.rulePrefixAt p i)(fst(snd entry))(snd(snd entry))).
Hypothesis installed:forall i entry,nth_error out i=Some entry->
  Env_find env3(cv_name(fst entry))=Some(info i entry) /\
  forall phi,cval3(cv_name(fst entry))phi=value phi(InductiveBlocks.recTgtAt p i).
Hypothesis pins:targetRecPins p block=ret tt.
Hypothesis types_run:classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
  (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))classes=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env2 envR g(classRecOf classes gens)gens classes=ret out.
Hypothesis context_levels:ctxLps ctx=InductiveBlocks.blockLps p.
Hypothesis prefix_eq:genPrefix g=pre.
Hypothesis elim_eq:genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p).
Variable original:list Expr.
Hypothesis original_support:DeclaredValueLevels.Support(ctxLps ctx)ctx ids data original.
Hypothesis sort_defined:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_defined:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis normal:forall phi dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Lemma normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep nf.
Proof. intros dep e nf hf hr;exact(proj1(normal (fun _=>0) dep e nf hr hf)). Qed.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env1 ctx d.
Hypothesis framed:forall m,m<k->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Variable phi:Name->nat.
Variables(cvs:list ConstantVal)(find:Name->option ConstantInfo)(holes:list Expr)(values:list V).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis prefix_fit:HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values.
Hypothesis growth:EnvironmentGrowth.Grows env1 cval1 env3 cval3.
Local Abbreviation dep:=(length pre).
Local Abbreviation params:=(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval1 env1 phi(w phi)k(u phi)indices frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids params).
Local Abbreviation rec:=(FrozenBlockRecursor.recursor C M H cval1 env1 phi ctx(w phi)(u phi)ids data base(Level_eval phi(genElim g))
  (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots values).
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env1 model1 phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_apps:FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)(frame carrier).
Hypothesis own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))(genClasses g).
Lemma values_length:length values=dep.
Proof.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval2 env2 phi _ _ _ prefix_fit)as hl.
  rewrite ConstructorFieldInvariants.readFields_length in hl;exact hl.
Qed.
Lemma parameter_count:length(genParams g)=genNumParams g.
Proof. rewrite gen_params,gen_np;exact(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))). Qed.
Lemma params_open:forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty.
Proof. rewrite gen_params;exact(BlockParameterValues.blockNestCtx_params _ _ _ _ _ context_run). Qed.
Lemma enough_params:ctxNumParams ctx<=length values.
Proof.
  rewrite values_length;pose proof prefix_run as hp;unfold prefixBinders in hp;destruct(optionMapM _ _)as[bs|];try discriminate;
    injection hp as he;rewrite <-he,length_app,length_map,parameter_count,gen_np;lia.
Qed.
Lemma images:RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx[]) /\
  RestoredTelescopeReading.SafeImages(hiAt ctx 0)dep(nestHoleImg ctx[]) /\
  FreeVariableReplacementReading.FreeImageLaw cval1 env1 phi(nestHoleImg ctx[])(hiAt ctx 0)dep(frame carrier)(HoleMonotonicity.consList values base).
Proof.
  pose proof(PrefixRestoration.images C M H cval1 env1 phi p cvs find ctx holes context_run(u phi)ids base carrier values enough_params former_apps)as hh;
    rewrite values_length in hh;exact hh.
Qed.
Theorem rhs_step:forall m j d xs c x cv nf cs recorded former name prop large cvout sorts rd recname rhs,
  m<k->nth_error(data m)j=Some d->nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->
  InductiveBlocks.findNameIdx(ctxNames ctx)name=Some m->cv_lparams cv=ctxLps ctx->
  checkSumCtor ops env1 env1 name(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large cv nf former=ret(cvout,sorts)->
  ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
  classCtorOf ops env2 p(map cv_type cvs)rd(genClasses g)c(cv,nf)=ret x->
  majorMember(nth c(genClasses g)defaultMajor)=Some m->genSlots g=readSlots rd->
  ClassMajorFacts.Coverage k(genClasses g)->
  Forall2(GeneratedSlotModel.Matches ctx ids d(genClasses g))(GeneratedSlotList.rows x)(slots m j)->
  ctorWalked x=replaceFVars(nestHoleImg ctx[])(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  GeneratedMinorResolution.Resolves env1(ctorWalked x)->
  classRecOf classes gens c=Some recname->
  classGenRule g(classRecOf classes gens)(map LParam ks)c x=Some rhs->hasFvar rhs=false->
  ConstructorU4Slots.FieldsScoped 0 pre->EnvironmentGrowth.Grows env2 cval2 env3 cval3->
  HoleMonotonicity.SpineFit cval1 env1 phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  SpineModel.apps(interp cval3 env3 phi base rhs)(values++xs)=
    RecursiveMinor.step C M H cval1 env1 phi ctx(w phi)(u phi)ids params data slots
      (FrozenBlockRecursor.minors C M(BlockPrefixPositions.minorPos g ctors)values)(m,(j,xs))
      (P.graph C rec(RecursiveHypothesis.pred C M H cval1 env1 phi ctx(w phi)(u phi)ids params data(m,(j,xs)))).
Proof.
  intros m j d xs c x cv nf cs recorded former name prop large cvout sorts rd recname rhs
    hm hd hcs hcvm hmember hlevels hctor hdatum hclass hown hslots hcoverage hmatches hwalk hresolved hrec hgen hclosed hprescope growth23 hx.
  assert(hin:In d(data m))by(eapply nth_error_In;exact hd).
  pose proof(SourceMinorFrames.readings C M H env1 model1 phi ops ctx(w phi)(u phi)ids data base values p cvs find holes
    context_run enough_params former_apps(normal phi)m d env1 cv former nf name(length(ids m))(ctxSort ctx)prop large cvout sorts recorded
    hlevels hmember hctor hdatum(annotated m hm d hin)env2(map cv_type cvs)rd(genClasses g)c x ctors g hclass own hown eq_refl)as hreadings.
  rewrite values_length in hreadings;destruct hreadings as[hdecl[hcount hfieldsread]].
  assert(hweak:Forall2(GeneratedSlotList.Matches ctx ids d)(GeneratedSlotList.rows x)(slots m j)).
  { induction hmatches as[|row s rows ss hh ht ih];[constructor|constructor;[exact(proj1 hh)|exact ih]]. }
  destruct(checked m hm d hin)as[hder hguards].
  destruct(SourceFieldInvariants.fields_scoped ops env1 normal_frame ctx[]_ _ _ _ _ _ _ hder(framed m hm d hin))as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env1 ctx[]_ _ _ _ _ _ _ hder)as[_[_ hnorm]];rewrite <-hnorm in hleaf.
  destruct images as[himages[hsafe himageLaw]].
  assert(hpre:prefixBinders g=Some(genPrefix g))by(rewrite prefix_eq;exact prefix_run).
  assert(hpreScope:ConstructorU4Slots.FieldsScoped 0(genPrefix g))by(rewrite prefix_eq;exact hprescope).
  assert(hdecl':Scoped(length(genPrefix g))(ctorDeclared x))by(rewrite prefix_eq;exact hdecl).
  assert(hsafe':RestoredTelescopeReading.SafeImages(hiAt ctx 0)(length(genPrefix g))(nestHoleImg ctx[]))by(rewrite prefix_eq;exact hsafe).
  destruct(GeneratedRuleApplication.rule_read C M H cval3 env3 phi g(classRecOf classes gens)(map LParam ks)c x rhs ctx ids d(slots m j)(nestHoleImg ctx[])
    hgen hclosed hpre parameter_count params_open hpreScope hdecl' hweak hfields hleaf himages hsafe' hcount hwalk)
    as[pos[ihmeta[fvs[res[ws[ihs[hpos[hopen[hws[hih hvalue]]]]]]]]]].
  rewrite prefix_eq in hopen,hih,hvalue.
  assert(hxlen:length xs=ctorNumFields x).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval1 env1 phi _ _ _ hx)as hl;
      unfold FlatBlockAccessibility.normalFields in hl;rewrite ConstructorFieldInvariants.readFields_length,<-hcount in hl;exact hl. }
  destruct(RecursorNameSelection.selected _ _ _ _ _ _ _ _ _ _ types_run rules_run hrec)
    as[ri[rcv[rc[incoming[major[rhss[hrout[hrname[hrshape hrtype]]]]]]]]].
  assert(hfit:HoleMonotonicity.SpineFit cval3 env3 phi base(FlatTelescopeAccessibility.readFields 0(pre++map fvarTypeD fvs))(values++xs)).
  { rewrite <-prefix_eq;apply(GeneratedRuleDomains.generated_fit C M H cval1 env1 cval2 env2 cval3 env3 phi growth growth23
      ops g(InductiveBlocks.blockK p)rc incoming c rcv hrtype(frame carrier)base values(FlatBlockAccessibility.normalFields ctx d)x fvs res xs).
    - rewrite prefix_eq;exact prefix_fit.
    - rewrite prefix_eq;exact hopen.
    - exact(MinorDeclarationSupport.declared_resolves p cvs find ctx holes context_run ops env1 env1 name(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
        prop large cv nf former cvout sorts hctor env2(map cv_type cvs)rd(genClasses g)c x m ctors hclass own hown).
    - rewrite prefix_eq;exact(proj1(hfieldsread fvs res hopen)).
    - exact hx. }
  pose proof(hvalue values xs base values_length hxlen hfit)as he.
  pose proof(SourceInstalledRuleHypotheses.hypotheses C M H env1 env2 env3 model1 model2 model3 ops p block ctx g pre isorts ids dss base ctors slots
    classes gens envR out installed pins types_run rules_run context_levels prefix_eq elim_eq original original_support sort_defined indices_defined
    normal checked framed arity slots_checked phi cvs find holes values context_run gen_params gen_np prefix_run prefix_fit growth annotated former_apps own
    m j d xs x fvs res ws ihs hm hd hx hmatches hopen hcount hwalk hws hresolved hih)as hihread.
  unfold ST in hihread,he;rewrite hihread in he.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hclass)as[e[pos'[ihmeta'[oldvs[tail[ks'[tyd[hfound[hval[hminor hrest]]]]]]]]]].
  assert(hname:ctorVal x=cv).
  { destruct hrest as[hop[hkind[hagree[hdecl0 ->]]]];reflexivity. }
  rewrite hslots,hname in hpos;cbn[fst]in hminor.
  destruct(MinorSlotFacts.minor_unique rd c(cv_name cv)pos' ihmeta' hminor pos ihmeta hpos)as[-> _].
  rewrite <-(BlockPrefixPositions.minor_position k g rd(genClasses g)ctors m c pos' cv nf j cs ihmeta' eq_refl hslots hcoverage hm hown hcs hcvm hminor)in he.
  exact he.
Qed.
End Reading.
End SourceInstalledRuleRHS.
Print Assumptions SourceInstalledRuleRHS.rhs_step.
