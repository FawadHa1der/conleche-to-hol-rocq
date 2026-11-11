(** Stored common parameters and actual source hole construction supply
    both initial root bindings and satisfaction at the read-back valuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  HoleMono SourceFrame SourceConstants SourceVariableBindings SourceOpenBindings HoleBindingSyntax
  StoredLfpDatum StoredFormerSyntax StoredContainerLeaf StoredParameterLiveFit SourceRootValuation SourceRootContext
  SourceNodeValuation SourceNodeContextMotive.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootStoredContext.
Import BlockInstallation BlockPositivity.
Section Root.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)(datum:StoredLfpDatum.Data V)(base:nat->V)(xs:list V)(holes:list Expr).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis names:StoredLfpDatum.names datum=ctxNames ctx.
Hypothesis members:length(ctxNames ctx)=StoredLfpDatum.members datum.
Hypothesis common:forall m cv caps,m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis param_count:length(ctxParams ctx)=ctxNumParams ctx.
Hypothesis stored_count:length(StoredLfpDatum.params datum phi)=ctxNumParams ctx.
Hypothesis bindings:SourceOpenBindings.Bound(ctxParams ctx).
Hypothesis hole_run:nestHoles ctx=Some holes.
Theorem satisfied:ctxNumParams ctx<=length xs->
  Sat cval env phi(SourceVariableBindings.ContextOf(ctxParams ctx))(SourceRootValuation.parameters ctx base xs)->
  StoredLfpDatum.ParameterSat C M H datum phi(SourceRootValuation.parameters ctx base xs)->
  SourceOpenBindings.Bound(ctxParams ctx++holes) /\
  SourceNodeContextMotive.Ready cval env phi ctx(ctxParams ctx++holes)
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs)[].
Proof.
  intros count sat stored.
  assert(raw:forall j cv caps,j<length(ctxNames ctx)->ctxFind ctx(nth j(ctxNames ctx)NAnon)=Some(CIInd cv caps)->
    cv_lparams cv=ctxLps ctx /\SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv) /\
    exists pds ids s,InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,InductiveBlocks.mkPis ids(ESort s)) /\
    HoleMonotonicity.SpineFit cval env phi base pds(firstn(ctxNumParams ctx)xs)).
  { intros j cv caps bound found.
    assert(member:j<StoredLfpDatum.members datum)by(rewrite <-members;exact bound).
    assert(entry:Env_find env(StoredLfpDatum.member datum j)=Some(CIInd cv caps))by(unfold StoredLfpDatum.member;rewrite names,<-lookup;exact found).
    destruct(StoredFormerSyntax.telescope env cval datum syntax j member)
      as[other[info[actual[rawBound[closed[declared[support shape]]]]]]].
    rewrite entry in actual;inversion actual;subst other info.
    destruct(shape phi)as[s[type level]].
    assert(bounded:bvarBound(cv_type cv)=0)by(pose proof(proj1(SourceFrame.bounded_spec _ 0)rawBound);lia).
    split;[exact(common j cv caps member entry)|split;[exact(conj declared(conj closed bounded))|]].
    exists(StoredLfpDatum.ownParams datum j phi),(StoredLfpDatum.indexFields datum j phi),s;split.
    - rewrite <-(StoredLfpDatum.parameter_length C M H datum cval clause j member phi)in stored_count.
      rewrite <-stored_count,type,StoredContainerLeaf.mkPis_append;apply StoredContainerLeaf.strip_prefix.
    - apply(StoredParameterLiveFit.satisfied C M H env cval datum syntax clause j phi base _ member);[|exact stored].
      rewrite length_firstn,Nat.min_l,stored_count;assumption||reflexivity. }
  split.
  - apply HoleBindingSyntax.holes;try assumption.
    intros j cv caps bound found;exact(proj2(proj1(proj2(raw j cv caps bound found)))).
  - apply(SourceRootContext.satisfied C M H env model phi ctx base xs holes lookup param_count bindings hole_run count sat raw).
Qed.
End Root.
End SourceRootStoredContext.
Print Assumptions SourceRootStoredContext.satisfied.
