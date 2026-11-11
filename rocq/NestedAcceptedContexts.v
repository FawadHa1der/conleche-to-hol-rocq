(** Source-checked root crests inhabit the actual parameter/member-hole
    context for every fitting common parameter vector. The complete nested
    operator therefore receives constructed frames and annotations, rather
    than caller-supplied context laws. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity FormerCheckFacts EnvironmentGrowth SourceClaims
  SourceVariableBindings SourceOpenBindings SourceFrame ParameterContextBridge ParameterHoleContext
  HoleMono HoleFrame NestedMonoMotive NestedRootData NestedConstructorChecks NestedCrestContext AcceptedBlockFrames.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAcceptedContexts.
Import BlockInstallation BlockPositivity SourceVariableBindings.
Section Contexts.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(phi:Name->nat)(ops:CheckerOps)
  (np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)(ctors:list(list(ConstantVal*nat)))
  (sorts:list(list(list Level)))(data:list(list NestedRootData.Datum))(base:nat->V).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis infer_current:forall d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 phi d e ty.
Hypothesis sort_current:forall d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Definition selected:=NestedConstructorChecks.datum ops env0 env1 np decl rawp p isRec cvs ctx holes ids ctors sorts data
  shape_run accepted context_run index_fields groups_run alignment.
Theorem known:forall m d,In d(nth m data[])->Known(ctxParams ctx++holes)(NestedRootData.crest d).
Proof.
  intros m d inside;destruct(selected m d inside)as[check[level checked]].
  exact(NestedCrestContext.known env0 env1 ops rawp p isRec cvs ctx holes accepted context_run unique d check level checked).
Qed.
Theorem framed:forall m d,In d(nth m data[])->
  ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros m d inside;destruct(selected m d inside)as[check[level checked]].
  exact(NestedCrestContext.framed C M H env0 env1 model1 phi ops rawp p isRec cvs ctx holes
    accepted context_run unique infer_current sort_current d check level checked).
Qed.
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv)/\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Theorem satisfied:forall values,
  (forall m cv,nth_error cvs m=Some cv->HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values)->
  forall u,NestedMonoMotive.Satisfied env1 model1 phi(ctxParams ctx++holes)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids(HoleMonotonicity.consList values base)).
Proof.
  intros values fits u rho rho'[x[y[hx[hy[-> ->]]]]].
  pose proof(ParameterHoleContext.satisfied C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids base
    accepted context_run unique growth types index_fields values fits)as sat.
  exact(conj(sat u x hx)(sat u y hy)).
Qed.
End Contexts.
End NestedAcceptedContexts.
Print Assumptions NestedAcceptedContexts.framed.
Print Assumptions NestedAcceptedContexts.satisfied.
