(** The old-supported root annotations are derived from the actual
    former checks. Later nested groups use semantic typing reflection,
    so outside-class key expressions need no raw support premise. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  AcceptedNameContext NestedStackSupport SourceVariableBindings SourceModelExtension SourceTablePresence
  SourceSupportedStackExtension SourceIndependentContextReflection.
Import ListNotations.
Unset Implicit Arguments.
Module SourceAcceptedRootReflection.
Import BlockInstallation BlockPositivity.
Lemma annotation:forall env e,constsResolve env e=true->constsResolve env(fvarTypeD e)=true.
Proof. intros env e supported;destruct e;try reflexivity;exact supported. Qed.
Section Root.
Context{V:Type}{ST:SetTheory V}.
Variables(env first next:Env)(cval nextval:Name->(Name->nat)->V)(ops:CheckerOps)
  (raw p:InductiveBlocks.BlockShape)(rec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env raw rec=ret(first,(cvs,p)).
Hypothesis context:blockNestCtx p cvs(Env_find first)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis old_types:forall name ci,Env_find env name=Some ci->constsResolve env(cv_type(toConstantVal ci))=true.
Hypothesis growth:SourceModelExtension.Holds first cval next nextval.
Hypothesis tables:env_tables next=env_tables first.
Hypothesis presence:SourceTablePresence.Holds first.
Theorem checked:forall phi,SourceIndependentContextReflection.Reflect first next cval nextval phi(ctxParams ctx++holes).
Proof.
  intros phi rho sat.
  assert(support:NestedStackSupport.Args first(SourceVariableBindings.ContextOf(ctxParams ctx++holes))).
  { apply NestedStackSupport.context,Forall_forall;intros a inside;apply in_map_iff in inside as[e[<- member]].
    apply annotation;exact(proj1(forallb_forall _ _)
      (AcceptedNameContext.images ops env first raw p rec cvs ctx holes accepted context unique old_types)e member). }
  exact(proj1(SourceSupportedStackExtension.context first next cval nextval growth tables presence
    (SourceVariableBindings.ContextOf(ctxParams ctx++holes))support phi rho)sat).
Qed.
End Root.
End SourceAcceptedRootReflection.
Print Assumptions SourceAcceptedRootReflection.checked.
