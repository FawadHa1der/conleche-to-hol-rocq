(** Full nested constructor-operator closure over the persistent signed
    foundation. The mutual accessibility theorem and executed absolute
    sort checks discharge all support and universe-bound premises. Only
    the real constructor annotation context and source checker services
    remain at this stage; the installed corollary supplies those services. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockInstall BlockPositivity CoreKnot CoreReduction OpenTyping HoleMono HoleAcc HoleFrame FlatTeleAcc
  SourceKnot SourcePropExecution SourceInstalledInvariant SourceClaims SourceOpenBindings SourceVariableBindings
  ParameterContextBridge SourceSignedContext NestedPosDeriv NestedMonoMotive NestedTelescopeAcc NestedRootData
  NestedAbsoluteData SourceNestedAccessibility SourceSignedNestedAccess SourceNestedRetainedBounds
  SourceNestedBlockAccessibility IndexedCtor IndexedCtorAccess.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedNestedBlock.
Import BlockInstallation BlockPositivity CoreKnot OpenTyping.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx)
  (u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list NestedRootData.Datum)(holes vars:list Expr).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation w:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Hypothesis foundation:SourceSignedContext.Holds C M H env cval ctx.
Hypothesis root:NestedPositivity.RootOk ctx.
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis depth:length vars=hiAt ctx 0.
Hypothesis bindings:SourceOpenBindings.Bound vars.
Hypothesis satisfied:NestedMonoMotive.Satisfied env model phi vars rel.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->NestedRootData.Checked ops env ctx holes d.
Hypothesis known:forall m,m<k->forall d,In d(data m)->SourceVariableBindings.Known vars(NestedRootData.crest d).
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->
  ParameterContextBridge.FramedType cval env phi(SourceVariableBindings.ContextOf vars)(hiAt ctx 0)(NestedRootData.crest d).
Hypothesis absolute:forall m,m<k->forall d,In d(data m)->NestedAbsoluteData.Checked ops env ctx d.
Section Checker.
Hypothesis calls:forall f,SourceKnot.Sound env model phi(pureKnot mode f).
Lemma normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Proof. exact(SourceKnot.whnf_sound env model phi(pureKnot mode fuel)(calls fuel)). Qed.
Lemma sorted:forall d ty v,opEnsureSort ops env d ty=ret v->SourceClaims.Red env model phi d ty(ESort v).
Proof.
  intros d ty v run;apply SourcePropExecution.ensure_sort in run.
  exact(SourceKnot.whnf_sound env model phi(pureKnot mode fuel)(calls fuel)d ty(ESort v)run).
Qed.
Lemma telescope:forall n cur kinds fs res trees,
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele[](hiAt ctx 0)n 0 cur kinds fs res)trees->
  NestedTelescopeAcc.Telescope C M H env model phi ctx w[](hiAt ctx 0)cur fs.
Proof.
  intros n cur kinds fs res trees deriv.
  pose proof(SourceSignedNestedAccess.checked C M H TupleExt TreeMeta OccChoice env model phi mode fuel ctx w
    foundation root eq_refl calls _ _ deriv)as ready.
  cbn[SourceNestedAccessibility.Result]in ready;rewrite Nat.add_0_r in ready;exact ready.
Qed.
Lemma domains:forall m,m<k->forall d,In d(data m)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
Proof.
  intros m member d inside rho rho0 related positive.
  destruct(checked m member d inside)as[unique[crest[ty[sv[trees[infer[sort[deriv rest]]]]]]]].
  destruct(absolute m member d inside)as[fvs[tail[sorts[levels[opened field_checks]]]]].
  pose proof(SourceNestedRetainedBounds.checked C M H env model phi ops ctx
    (SourceKnot.infer_sound env model phi(pureKnot mode fuel)(calls fuel))sorted normal
    [](hiAt ctx 0)(NestedRootData.arity d)0(NestedRootData.crest d)(NestedRootData.kinds d)
    (NestedRootData.fields d)(NestedRootData.result d)trees deriv)as bound.
  rewrite Nat.add_0_r in bound.
  exact(bound(SourceVariableBindings.ContextOf vars)(annotated m member d inside)fvs tail(ctxSort ctx)[]sorts
    opened field_checks rho(proj1(satisfied rho rho0 related))positive).
Qed.
Theorem fit_accessible:exists A,HoleAccessibility.SmallAt C M w A/\
  IndexedConstructorAccess.FitAcc C M H cval env phi w k u indices frame
    (SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data)A.
Proof.
  exact(SourceNestedBlockAccessibility.fit_accessible C M H env model phi ops ctx w u ids params data holes vars
    normal arity depth bindings satisfied checked known annotated domains telescope).
Qed.
Theorem operator_closed:exists l,Tuples.IsClosedTuple C M w k indices
  (IndexedConstructors.operator C M H cval env phi w u indices frame
    (SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data))l.
Proof.
  exact(SourceNestedBlockAccessibility.operator_closed C M H env model phi ops ctx w u ids params data holes vars
    normal arity depth bindings satisfied checked known annotated domains telescope TupleExt TreeMeta).
Qed.
Theorem constructor_mem:forall m t j fs xs,m<k->P.mem C t(indices m)->
  IndexedConstructorAccess.FitsAt C M H cval env phi u frame(SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data)
    (IndexedConstructors.carrier C M H cval env phi w k u indices frame(SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data))m t j fs xs->
  P.mem C(IndexedConstructors.injection C M w j xs)
    (P.app C M(IndexedConstructors.carrier C M H cval env phi w k u indices frame(SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data)m)t).
Proof.
  exact(SourceNestedBlockAccessibility.constructor_mem C M H env model phi ops ctx w u ids params data holes vars
    normal arity depth bindings satisfied checked known annotated domains telescope TupleExt TreeMeta).
Qed.
End Checker.
Theorem installed:SourceInstalledInvariant.Holds C M H env model->verifiedChecks mode=true->
  exists l,Tuples.IsClosedTuple C M w k indices
    (IndexedConstructors.operator C M H cval env phi w u indices frame
      (SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data))l.
Proof.
  intros invariant verified;apply operator_closed;intro f.
  exact(SourceInstalledInvariant.core C M H env model invariant phi f mode verified).
Qed.
End Model.
End SourceSignedNestedBlock.
Print Assumptions SourceSignedNestedBlock.operator_closed.
