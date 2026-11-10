(** Assemble the entire generated IH list from the actual installed
    classRecOf names. Named prefix readings, ordered row alignment, image
    laws and root-parameter removal are derived here. The original source
    frame facts remain explicit and are supplied by accepted block bridges. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FlatBlockAccess RecursiveMinor
  BlockPrefixPositions DeclaredValueLevels FrozenBlockRecursor FrozenRecursorInvariance
  RecursorNameSelection GeneratedRecursorLevels GeneratedLambdaReading GeneratedPrefixReading SourceInstalledRecursorReading GeneratedRuleValues SourceGeneratedRuleRuntime GeneratedIHReading GeneratedSlotModel GeneratedMinorScopes
  BlockHoleFacts BlockParameterValues PrefixRestoration FormerReplacementReading ClassOwnMetadata BlockPrefixBindings
  RestoredTelescopeSyntax RestoredTelescopeReading IndexedCtor HoleFrame RecursiveHypothesis FlatRecursorValue CurriedIndexRecursor GeneratedMinorResolution EnvironmentGrowth CtorReturn FieldInvariants FreeReplacementReading GeneratedSlotList.
From ConLeche Require Import SourceClaims SourceFrame SourceFramedReading SourceFieldInvariants SourceMinorFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledRuleHypotheses.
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
Theorem hypotheses:forall m j d xs x fvs res ws ihs,
  m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval1 env1 phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  Forall2(GeneratedSlotModel.Matches ctx ids d(genClasses g))(GeneratedSlotList.rows x)(slots m j)->
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  ctorNumFields x=length(FlatBlockAccessibility.datumNormals d)->
  ctorWalked x=replaceFVars(nestHoleImg ctx[])(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->GeneratedMinorResolution.Resolves env1(ctorWalked x)->
  optionFilterMapM(GeneratedLambdaReading.ihGenerate g(classRecOf classes gens)(map LParam ks)x fvs ws
    (GeneratedLambdaReading.prefixVars g dep)dep)(seq 0(ctorNumFields x))=Some ihs->
  map(fun ih=>interp cval3 env3 phi(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base))
    (readAt(dep+ctorNumFields x)ih))ihs=
  RecursiveMinor.hypotheses C M H cval1 env1 phi ctx(w phi)(u phi)ids params data slots m j xs
    (P.graph C rec(RecursiveHypothesis.pred C M H cval1 env1 phi ctx(w phi)(u phi)ids params data(m,(j,xs)))).
Proof.
  intros m j d xs x fvs res ws ihs hm hd hx hmatches hopen hcount hwalk hws hresolved hgen.
  assert(hweak:Forall2(GeneratedSlotList.Matches ctx ids d)(GeneratedSlotList.rows x)(slots m j)).
  { induction hmatches as[|row s rows ss hs ht ih];[constructor|constructor;[exact(proj1 hs)|exact ih]]. }
  unfold RecursiveMinor.hypotheses;apply(GeneratedRuleValues.values V g(classRecOf classes gens)(map LParam ks)x fvs ws
    (GeneratedLambdaReading.prefixVars g dep)dep ctx ids d(slots m j)ihs _ _ hweak hgen).
  intros l row s hrow hslot hmatch.
  destruct(BlockRecursorFacts.Forall2_nth_error _ _ _ _ _ hmatches l row hrow)as[s'[hs' hstrong]].
  rewrite hslot in hs';inversion hs';subst s';clear hs'.
  destruct(BlockPrefixBindings.matched_root p cvs find ctx holes context_run ctors(genClasses g)own ids d row s hstrong)
    as[name[levels[ps[hroot hnp]]]].
  pose proof(GeneratedRuleValues.rows _ _ _ _ _ _ _ _ _ _ hgen)as hrows.
  destruct(BlockRecursorFacts.Forall2_nth_error _ _ _ _ _ hrows l row hrow)as[ih[hih hcall]].
  destruct row as[i[cls tele]];cbn[fst snd]in hcall,hstrong,hnp.
  destruct(GeneratedSlotList.rows_member _ _ _ _(nth_error_In _ _ hrow))as[hib hk].
  assert(hex:exists r,classRecOf classes gens cls=Some r).
  { unfold GeneratedLambdaReading.ihGenerate in hcall;rewrite(nth_error_nth _ _ FieldOrdinary hk)in hcall.
    destruct(ihParts _ _ _ _ _)as[[vs args]|];try discriminate;cbn[optionBind]in hcall;
      destruct(classRecOf classes gens cls)as[r|]eqn:hr;try discriminate;exists r;reflexivity. }
  destruct hex as[r hrec];destruct images as[hc[hs hl]].
  eapply(SourceGeneratedRuleRuntime.runtime_row C M H env1 model1 cval3 env3 phi ops ctx(w phi)(u phi)ids params data growth
    (normal phi)checked annotated arity m j d xs hm hd hx g(classRecOf classes gens)(map LParam ks)x dep fvs res ws l(i,(cls,tele))s
    (nestHoleImg ctx[])values base name levels ps rec r hrow hmatch hopen hcount hwalk hws hresolved hc hs hl values_length hroot hnp hrec parameter_count params_open).
  pose proof(SourceInstalledRecursorReading.prefix_read C M H env1 env2 env3 model1 model2 model3 ops p block ctx g pre isorts ids dss base ctors slots
    classes gens envR out installed pins types_run rules_run context_levels prefix_eq elim_eq original original_support sort_defined indices_defined
    normal_frame checked framed arity slots_checked cls r(RecursiveMinor.slotTarget s)hrec(proj2 hstrong)(proj1(proj2(proj2 hmatch)))
    parameter_count params_open phi values xs base values_length prefix_fit)as hr.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval1 env1 phi _ _ _ hx)as hlen;
    unfold FlatBlockAccessibility.normalFields in hlen;rewrite ConstructorFieldInvariants.readFields_length,<-hcount in hlen.
  rewrite hlen in hr;exact hr.
Qed.
End Reading.
End SourceInstalledRuleHypotheses.
Print Assumptions SourceInstalledRuleHypotheses.hypotheses.
