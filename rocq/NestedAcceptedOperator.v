(** Complete full-nested root operator from actual accepted constructor
    data and fitted common parameters. Context satisfaction, annotations,
    finite accessibility and absolute universe bounds are all derived.
    Semantic services and prior stored families are supplied by the
    temporary checker stage; no operator or constructor-model kit appears. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity CoreKnot FormerCheckFacts AcceptedBlockMetadata AcceptedBlockFrames
  EnvironmentGrowth SourceClaims SourceServices SourcePropExecution SourceKnot SourceSignedContext NestedPosDeriv NestedRootContext
  SourceVariableBindings SourceOpenBindings ParameterContextBridge HoleMono HoleAcc HoleFrame FlatTeleAcc
  NestedRootData NestedConstructorChecks NestedAcceptedContexts NestedAbsoluteData NestedConstructorOutputs
  SourceSignedNestedBlock SourceNestedBlockAccessibility IndexedCtor IndexedCtorAccess.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAcceptedOperator.
Import BlockInstallation BlockPositivity CoreKnot SourceVariableBindings.
Section Operator.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(phi:Name->nat)(mode:CheckMode)(fuel:nat)
  (np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)(ctors:list(list(ConstantVal*nat)))
  (sorts:list(list(list Level)))(data:list(list NestedRootData.Datum))(base:nat->V)(values:list V)(u:nat->nat).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation params:=(HoleMonotonicity.consList values base).
Local Abbreviation w:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval1 env1 phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval1 env1 phi k u ids params).
Local Abbreviation fields:=(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m data[])).
Local Abbreviation results:=(SourceNestedBlockAccessibility.results ctx(fun m=>nth m data[])).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv)/\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis common_fit:forall m cv,nth_error cvs m=Some cv->HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values.
Hypothesis foundation:SourceSignedContext.Holds C M H env1 cval1 ctx.
Hypothesis calls:forall f,SourceKnot.Sound env1 model1 phi(pureKnot mode f).
Definition infer:=SourceKnot.infer_sound env1 model1 phi(pureKnot mode fuel)(calls fuel).
Lemma sort:forall d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Proof. intros d ty s run;apply SourcePropExecution.ensure_sort in run;exact(SourceKnot.whnf_sound env1 model1 phi(pureKnot mode fuel)(calls fuel)d ty(ESort s)run). Qed.
Lemma checked:forall m,m<k->forall d,In d(nth m data[])->NestedRootData.Checked ops env1 ctx holes d.
Proof.
  intros m bound d inside;exact(proj2(proj2(NestedConstructorChecks.datum ops env0 env1 np decl rawp p isRec cvs ctx holes ids ctors sorts data
    shape_run accepted context_run index_fields groups_run alignment m d inside))).
Qed.
Lemma absolute:forall m,m<k->forall d,In d(nth m data[])->NestedAbsoluteData.Checked ops env1 ctx d.
Proof.
  pose proof(NestedAbsoluteData.groups ops env1 ctx holes ctors data alignment abs_run)as all.
  intros m bound d inside;destruct(nth_error data m)as[row|]eqn:atrow.
  - rewrite(nth_error_nth _ _ [] atrow)in inside.
    exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)all row(nth_error_In _ _ atrow))d inside).
  - apply nth_error_None in atrow;rewrite nth_overflow in inside by exact atrow;contradiction.
Qed.
Lemma root:NestedPositivity.RootOk ctx.
Proof. exact(NestedRootContext.checked ops env0 rawp isRec env1 cvs p ctx holes accepted context_run unique). Qed.
Lemma arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Proof. exact(AcceptedBlockMetadata.arity ops env0 env1 rawp p isRec cvs ctx holes accepted context_run unique ids index_fields). Qed.
Lemma known:forall m,m<k->forall d,In d(nth m data[])->Known(ctxParams ctx++holes)(NestedRootData.crest d).
Proof.
  intros m bound d inside;eapply NestedAcceptedContexts.known;try eassumption.
Qed.
Lemma annotated:forall m,m<k->forall d,In d(nth m data[])->
  ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros m bound d inside;eapply NestedAcceptedContexts.framed;try eassumption;[exact infer|exact sort].
Qed.
Theorem fit_accessible:exists A,HoleAccessibility.SmallAt C M w A/\
  IndexedConstructorAccess.FitAcc C M H cval1 env1 phi w k u indices frame fields results A.
Proof.
  eapply SourceSignedNestedBlock.fit_accessible with(env:=env1)(model:=model1)(mode:=mode)(fuel:=fuel)
    (holes:=holes)(vars:=ctxParams ctx++holes);try eassumption.
  - exact root.
  - exact arity.
  - exact(AcceptedBlockFrames.depth env1 p cvs ctx holes context_run).
  - exact(AcceptedBlockFrames.bindings ops env0 env1 rawp p isRec cvs ctx holes accepted context_run unique).
  - eapply NestedAcceptedContexts.satisfied;try eassumption.
  - exact checked.
  - exact known.
  - exact annotated.
  - exact absolute.
Qed.
Theorem operator_closed:exists l,Tuples.IsClosedTuple C M w k indices
  (IndexedConstructors.operator C M H cval1 env1 phi w u indices frame fields results)l.
Proof.
  eapply SourceSignedNestedBlock.operator_closed with(env:=env1)(model:=model1)(mode:=mode)(fuel:=fuel)
    (holes:=holes)(vars:=ctxParams ctx++holes);try eassumption.
  - exact root.
  - exact arity.
  - exact(AcceptedBlockFrames.depth env1 p cvs ctx holes context_run).
  - exact(AcceptedBlockFrames.bindings ops env0 env1 rawp p isRec cvs ctx holes accepted context_run unique).
  - eapply NestedAcceptedContexts.satisfied;try eassumption.
  - exact checked.
  - exact known.
  - exact annotated.
  - exact absolute.
Qed.
End Operator.
End NestedAcceptedOperator.
Print Assumptions NestedAcceptedOperator.operator_closed.
