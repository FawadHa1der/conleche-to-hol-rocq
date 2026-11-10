(** Every actual installed recursor entry reads its assigned graph value,
    including entries not selected as the first classRecOf representative.
    Duplicate class positions do not justify identifying source names;
    reading is established at the actual checked output position. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FlatBlockAccess RecursiveMinor
  BlockPrefixPositions DeclaredValueLevels FrozenBlockRecursor FrozenRecursorInvariance
  RecursorNameSelection RecursorBatchFacts GeneratedRecursorLevels GeneratedLambdaReading GeneratedPrefixReading SourceFrame SourceFrozenInvariance.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledRecursorEntry.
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
Theorem constant_read:forall i cv major rhss m,nth_error out i=Some(cv,(major,rhss))->
  majorMember major=Some m->m<k->forall phi rho,
  interp cval3 env3 phi rho(EConst(cv_name cv)(map LParam ks))=value phi m.
Proof.
  intros i cv major rhss m hout hown hm phi rho.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ rules_run i cv major rhss hout)as[c[hcv[hcl[hmajor hrules]]]].
  destruct(RecursorBatchFacts.types_indexed _ _ _ _ _ _ _ _ types_run i cv hcv)as[rc[incoming[c'[hrc[hinc[hcl' ht]]]]]].
  rewrite hcl in hcl';inversion hcl';subst c'.
  destruct(installed i(cv,(major,rhss))hout)as[hfind hvalue].
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ ht)as[htarget[_[_[_[hu rest]]]]].
  rewrite <-hmajor,hown in htarget.
  assert(hlevels:cv_lparams cv=ks).
  { rewrite hu;exact(GeneratedRecursorLevels.pins_levels p block pins rc(nth_error_In _ _ hrc)). }
  assert(hsupport:DeclaredValueLevels.Support ks ctx ids data(FlatTelescopeAccessibility.readFields 0 pre)).
  { rewrite <-hlevels,<-prefix_eq;exact(GeneratedRecursorLevels.support ops env2 p block g rc incoming c cv ctx ids data original
      pins(nth_error_In _ _ hrc)context_levels ht original_support). }
  cbn[interp];change(Env_find env3(cv_name cv)=Some(info i(cv,(major,rhss))))in hfind;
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
End Reading.
End SourceInstalledRecursorEntry.
Print Assumptions SourceInstalledRecursorEntry.constant_read.
