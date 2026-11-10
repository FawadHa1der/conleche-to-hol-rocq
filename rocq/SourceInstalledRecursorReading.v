(** Actual classRecOf names read the graph values installed by the checked
    batch. The lookup/value premise is exactly the already-constructed
    batch assignment, not a value-typing or reduction conclusion. Universe
    identity support is derived from each executed generated type check. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FlatBlockAccess RecursiveMinor
  BlockPrefixPositions DeclaredValueLevels FrozenBlockRecursor SourceFrozenInvariance
  RecursorNameSelection GeneratedRecursorLevels GeneratedLambdaReading GeneratedPrefixReading SourceFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledRecursorReading.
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
Hypothesis normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env1 ctx d.
Hypothesis framed:forall m,m<k->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Theorem constant_read:forall cls name m,classRecOf classes gens cls=Some name->
  majorMember(nth cls(genClasses g)defaultMajor)=Some m->m<k->forall phi rho,
  interp cval3 env3 phi rho(EConst name(map LParam ks))=value phi m.
Proof.
  intros cls name m hrec hown hm phi rho.
  destruct(RecursorNameSelection.selected _ _ _ _ _ _ _ _ _ _ types_run rules_run hrec)
    as[i[cv[rc[incoming[major[rhss[hi[hn[hrc ht]]]]]]]]].
  destruct(installed i(cv,(major,rhss))hi)as[hfind hvalue].
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ ht)as[htarget[_[_[_[hu rest]]]]].
  rewrite hown in htarget.
  assert(hlevels:cv_lparams cv=ks).
  { rewrite hu;exact(GeneratedRecursorLevels.pins_levels p block pins rc(nth_error_In _ _ hrc)). }
  assert(hsupport:DeclaredValueLevels.Support ks ctx ids data(FlatTelescopeAccessibility.readFields 0 pre)).
  { rewrite <-hlevels,<-prefix_eq;exact(GeneratedRecursorLevels.support ops env2 p block g rc incoming cls cv ctx ids data original
      pins(nth_error_In _ _ hrc)context_levels ht original_support). }
  subst name;cbn[interp];change(Env_find env3(cv_name cv)=Some(info i(cv,(major,rhss))))in hfind;
    rewrite hfind;cbn[toConstantVal info fst snd];rewrite hlevels,hvalue.
  unfold InductiveBlocks.recTgtAt;rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec hrc),htarget.
  unfold value;apply(SourceFrozenInvariance.value_identity C M H cval1 cval2 env1 env2 phi ops ctx ks(ctxSort ctx)(genElim g)isorts ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots).
  - exact(em_cval_congr model1).
  - exact(em_cval_congr model2).
  - apply GeneratedRecursorLevels.params_level;rewrite <-context_levels;exact sort_defined.
  - rewrite elim_eq;apply GeneratedRecursorLevels.elim_defined.
  - intros q hq;apply GeneratedRecursorLevels.params_level;rewrite <-context_levels;exact(indices_defined q hq).
  - exact hsupport.
  - exact normal_frame.
  - exact checked.
  - exact framed.
  - exact arity.
  - exact slots_checked.
  - exact hm.
Qed.
Theorem prefix_read:forall cls name m,classRecOf classes gens cls=Some name->
  majorMember(nth cls(genClasses g)defaultMajor)=Some m->m<k->
  length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  forall phi values fields rho,length values=length pre->
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  interp cval3 env3 phi(HoleMonotonicity.consList fields(HoleMonotonicity.consList values rho))
    (readAt(length pre+length fields)(mkAppN(EConst name(map LParam ks))(GeneratedLambdaReading.prefixVars g(length pre))))=
  FrozenBlockRecursor.atPrefix C M H cval1 env1 phi ctx(w phi)(u phi)ids data base(Level_eval phi(genElim g))
    (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots values m.
Proof.
  intros cls name m hrec hown hm hparams hopen phi values fields rho hv hf;unfold readAt;
    rewrite closeN_mkAppN,SpineModel.interp_apps,map_map;cbn[closeN];rewrite(constant_read cls name m hrec hown hm).
  pose proof(GeneratedPrefixReading.prefix_values C M H cval3 env3 phi g(length pre)hparams hopen values fields rho hv)as hp;
    unfold ST,readAt in hp;unfold ST;rewrite hp.
  unfold value;exact(FrozenBlockRecursor.prefix_app C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))(BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m values hf).
Qed.
End Reading.
End SourceInstalledRecursorReading.
Print Assumptions SourceInstalledRecursorReading.constant_read.
Print Assumptions SourceInstalledRecursorReading.prefix_read.
