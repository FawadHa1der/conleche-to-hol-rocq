(** Accessibility motive for a full keyed field derivation. Bounds read
    only non-hole slots mentioned by the retained normal output, together
    with parameter positions (upstream MentP includes parameters mentioned
    only inside annotations). The
    all-valuation bound and its invariance permit the actual U4 guard to
    assemble a uniform constructor bound, including nested field kinds. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity OpenTyping HoleMono HoleAcc FlatPosAcc SourceVariableBindings SourceOpenBindings
  ParameterContextBridge NestedMonoMotive NestedComparableRelation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAccMotive.
Section Motive.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:BlockPositivity.NestCtx)(w:nat).
Local Abbreviation cval:=(em_cval model).
Definition Invariant (prog:list BlockPositivity.NestHole) d nf(bound:(nat->V)->V):=forall ignored,
  HoleMonotonicity.NoBVar ignored(OpenTyping.readAt d nf)->forall rho rho',
  (forall i,i<d->d-1-i<BlockPositivity.ctxNumParams ctx->rho i=rho' i)->
  HoleMonotonicity.AgreeOff(fun i=>HoleMonotonicity.closedHoles d(BlockPositivity.ctxNumParams ctx)
    (BlockPositivity.hiAt ctx(length prog))i\/ignored i)rho rho'->bound rho=bound rho'.
Definition Conclusion prog d nf q r e:=
  (w<>0->HoleAccessibility.PtOn C M H cval env phi r e)/\
  exists bound,HoleAccessibility.AccOn C M H cval env phi w q r bound e /\
    (forall rho,HoleAccessibility.SmallAt C M w(bound rho))/\Invariant prog d nf bound.
Definition Field prog d e nf:=forall vars,length vars=d->SourceOpenBindings.Bound vars->
  SourceVariableBindings.Known vars e->forall q r,BlockPositivity.hiAt ctx(length prog)<=d->
  FlatPositivityAcc.AccHoleFrame ctx prog d q r->
  ParameterContextBridge.FramedType cval env phi(SourceVariableBindings.ContextOf vars)d e->
  NestedMonoMotive.Satisfied env model phi vars r->
  (w<>0->HoleAccessibility.PtFreeOn C M H q r)->
  NestedComparableRelation.Symmetric r->NestedComparableRelation.LeftReflexive r->Conclusion prog d nf q r(OpenTyping.readAt d e).
End Motive.
End NestedAccMotive.
