(** Drop the actual root holes after reflecting the accepted root context.
    The retained valuation is exactly the original parameter prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  SourceVariableBindings SourceIndependentContextReflection SourceNodeValuation SourceRootValuation HoleMono FlatFieldTelescope NestedHoleRelation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootParameterContext.
Import BlockPositivity.
Section Root.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V)(phi:Name->nat)(ctx:NestCtx)(holes:list Expr).
Theorem checked:forall base xs,length holes=length(ctxNames ctx)->
  SourceIndependentContextReflection.Reflect env next cval nextval phi(ctxParams ctx++holes)->
  Sat nextval next phi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))
    (SourceNodeValuation.trueVal C M H nextval next phi ctx base xs[])->
  Sat cval env phi(SourceVariableBindings.ContextOf(ctxParams ctx))(SourceRootValuation.parameters ctx base xs).
Proof.
  intros base xs count reflect sat.
  pose proof(SourceIndependentContextReflection.prefix env cval phi(ctxParams ctx)holes _ (reflect _ sat))as parameters.
  assert(frame:(fun i=>SourceNodeValuation.trueVal C M H nextval next phi ctx base xs[](i+length holes))=
    SourceRootValuation.parameters ctx base xs).
  { apply TupleExt;intro i;unfold SourceNodeValuation.trueVal,SourceNodeValuation.values.
    rewrite <-FlatFieldTelescope.consList_append.
    assert(size:length(SourceNodeValuation.holeValues C M H nextval next phi ctx base xs[])=length holes).
    { unfold SourceNodeValuation.holeValues;rewrite length_map,length_seq,count;unfold hiAt;cbn[length];lia. }
    rewrite <-size,NestedHoleRelation.cons_high;reflexivity. }
  rewrite frame in parameters;exact parameters.
Qed.
End Root.
End SourceRootParameterContext.
Print Assumptions SourceRootParameterContext.checked.
