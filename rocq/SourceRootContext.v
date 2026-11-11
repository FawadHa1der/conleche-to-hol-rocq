(** The initial concrete source context is satisfied by the actual
    installed former applications. Its values are the fitted parameter
    prefix and the checker's own read-back, with no hole-value oracle. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity OpenTyping
  HoleMono SourceFrame SourceConstants SourceVariableBindings SourceOpenBindings HoleBindingSyntax
  SourceHoleSatisfaction BlockHoleFacts MemberHoleAnnotations SourceRootValuation SourceRootHoleTyping
  SourceNodeValuation SourceNodeContextMotive SourceStackBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootContext.
Import BlockInstallation BlockPositivity OpenTyping.
Section Root.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V)(holes:list Expr).
Local Abbreviation cval:=(em_cval model).
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis param_count:length(ctxParams ctx)=ctxNumParams ctx.
Hypothesis bindings:SourceOpenBindings.Bound(ctxParams ctx).
Hypothesis hole_run:nestHoles ctx=Some holes.
Theorem satisfied:ctxNumParams ctx<=length xs->
  Sat cval env phi(SourceVariableBindings.ContextOf(ctxParams ctx))
    (SourceRootValuation.parameters ctx base xs)->
  (forall j cv caps,j<length(ctxNames ctx)->ctxFind ctx(nth j(ctxNames ctx)NAnon)=Some(CIInd cv caps)->
    cv_lparams cv=ctxLps ctx /\SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv) /\
    exists pds ids s,InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,InductiveBlocks.mkPis ids(ESort s)) /\
    HoleMonotonicity.SpineFit cval env phi base pds(firstn(ctxNumParams ctx)xs))->
  SourceNodeContextMotive.Ready cval env phi ctx(ctxParams ctx++holes)
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs)[].
Proof.
  intros count sat former;split;[constructor|rewrite SourceStackBindings.empty].
  assert(frames:Forall(SourceFrame.Frame(ctxNumParams ctx))(ctxParams ctx)).
  { rewrite <-param_count;apply Forall_forall;intros a inside;apply HoleBindingSyntax.frame_member;assumption. }
  rewrite(SourceRootValuation.value C M H cval env phi ctx base xs count frames).
  apply SourceHoleSatisfaction.append.
  - rewrite length_map;exact(eq_sym(proj1(BlockHoleFacts.nestHoles_vars ctx holes hole_run))).
  - exact sat.
  - intros j h found.
    destruct(MemberHoleAnnotations.hole_entry ctx holes hole_run j h found)as[cv[caps[ty[bound[entry[instantiate same]]]]]].
    destruct(former j cv caps bound entry)as[declared[scoped[pds[ids[s[strip fit]]]]]].
    rewrite lookup in entry.
    assert(size:length(firstn(ctxNumParams ctx)xs)=length(ctxParams ctx))by(rewrite length_firstn,Nat.min_l,param_count;assumption||reflexivity).
    destruct(SourceRootHoleTyping.actual env model phi(ctxParams ctx)_ cv caps ty pds ids s base(firstn(ctxNumParams ctx)xs)
      bindings entry scoped ltac:(rewrite param_count;exact strip)instantiate size fit)as[framed[typed member]].
    exists ty;split;[rewrite param_count;exact same|split;[exact framed|split;[exact typed|]]].
    rewrite(@nth_indep V _ _ pt(SourceRootValuation.former C M H cval env phi ctx base xs NAnon))by(rewrite length_map;exact bound).
    rewrite map_nth;unfold SourceRootValuation.former;rewrite <-declared,<-param_count;exact member.
Qed.
End Root.
End SourceRootContext.
Print Assumptions SourceRootContext.satisfied.
