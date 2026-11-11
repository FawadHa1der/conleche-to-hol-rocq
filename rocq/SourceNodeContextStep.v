(** The concrete read-back valuation satisfies a newly pushed source
    variable whenever its actual named former inhabits the specialized
    annotation. The context and valuation are both computed here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity OpenTyping HoleMono GeneratedPrefixClosed SourceFrame FlatPosMono
  SourceVariableBindings OpenCanonicalContext SourceStackBindings
  SourceNodeReadback SourceNodeValuation SourceNodeValuationStep.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeContextStep.
Import BlockPositivity OpenTyping.
Lemma vars_step:forall ctx root occ h,length root=hiAt ctx 0->
  SourceStackBindings.vars ctx root(h::occ)=SourceStackBindings.vars ctx root occ++
    [EFVar(hiAt ctx(length occ))(SourceStackBindings.holeType ctx h)].
Proof.
  intros ctx root occ h depth;unfold SourceStackBindings.vars;cbn[rev].
  rewrite SourceStackBindings.extend_append,length_rev;cbn[SourceStackBindings.extend].
  replace(length root+length occ)with(hiAt ctx(length occ))by(rewrite depth;unfold hiAt;lia).
  apply app_assoc.
Qed.
Section Context.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Theorem snoc:forall occ h,length root=hiAt ctx 0->ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack occ->
  Forall(SourceFrame.Frame(hiAt ctx(length occ)))(keyArgs(holeKey h))->
  FlatPositivityMono.TypeAt cval env phi(trueVal occ)(hiAt ctx(length occ))(SourceStackBindings.holeType ctx h)->
  P.mem C(interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))
    (mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))(keyArgs(holeKey h)))))
    (interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))(SourceStackBindings.holeType ctx h)))->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root occ))(trueVal occ)->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root(h::occ)))(trueVal(h::occ)).
Proof.
  intros occ h depth count parameters stack frames[typed sort]member satisfied.
  rewrite(vars_step ctx root occ h depth),<-(SourceStackBindings.depth ctx root occ depth),OpenCanonicalContext.context_snoc.
  rewrite SourceStackBindings.depth by exact depth.
  rewrite(SourceNodeValuationStep.push_application C M H cval env phi ctx base xs h occ count parameters stack frames).
  apply Sat_cons;repeat split;assumption.
Qed.
End Context.
End SourceNodeContextStep.
Print Assumptions SourceNodeContextStep.snoc.
