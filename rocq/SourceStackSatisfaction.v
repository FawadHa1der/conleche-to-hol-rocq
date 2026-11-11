(** An entire group of actual former applications extends the concrete
    source context. Earlier holes remain fixed in every subsequent
    annotation and argument; arbitrary nested groups are allowed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono FlatPosMono GeneratedPrefixClosed SourceFrame SourceSpines HoleBindingSyntax SourceVariableBindings
  SourceStackBindings SourceNodeReadback SourceNodeValuation SourceNodeContextStep SourceNodeValuationExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStackSatisfaction.
Import BlockPositivity OpenTyping.
Section Context.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Definition TypedHole occ h:=
  Forall(SourceFrame.Frame(hiAt ctx(length occ)))(keyArgs(holeKey h)) /\
  SourceFrame.Frame(hiAt ctx(length occ))(SourceStackBindings.holeType ctx h) /\
  FlatPositivityMono.TypeAt cval env phi(trueVal occ)(hiAt ctx(length occ))(SourceStackBindings.holeType ctx h) /\
  P.mem C(interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))
    (mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))(keyArgs(holeKey h)))))
    (interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))(SourceStackBindings.holeType ctx h))).
Theorem extend:forall extra occ,length root=hiAt ctx 0->ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack occ->
  Forall(TypedHole occ)extra->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root occ))(trueVal occ)->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root(extra++occ)))(trueVal(extra++occ)).
Proof.
  induction extra as[|h extra ih];intros occ depth count parameters stack holes satisfied;[exact satisfied|].
  inversion holes as[|? ? typed rest];subst;destruct typed as[frames[framed[typed member]]].
  cbn[List.app];apply(SourceNodeContextStep.snoc C M H cval env phi ctx base xs root(extra++occ)h depth count parameters).
  - apply Forall_app;split;[|exact stack].
    apply Forall_forall;intros other inside.
    destruct(proj1(Forall_forall _ _)rest other inside)as[otherFrames _].
    apply Forall_forall;intros a found;exact(proj1(proj2(proj1(Forall_forall _ _)otherFrames a found))).
  - apply Forall_forall;intros a inside;apply(HoleBindingSyntax.frame_mono(hiAt ctx(length occ))).
    + rewrite length_app;unfold hiAt;lia.
    + exact(proj1(Forall_forall _ _)frames a inside).
  - exact(SourceNodeValuationExtension.typing C M H cval env phi ctx base xs extra occ _ framed typed).
  - rewrite(SourceNodeValuationExtension.reading C M H cval env phi ctx base xs extra occ _ framed).
    rewrite(SourceNodeValuationExtension.reading C M H cval env phi ctx base xs extra occ _).
    + exact member.
    + apply SourceSpines.frame;split;[unfold SourceFrame.Frame,SourceFrame.WScoped,SourceFrame.LeavesBounded;cbn;tauto|exact frames].
  - exact(ih occ depth count parameters stack rest satisfied).
Qed.
End Context.
End SourceStackSatisfaction.
Print Assumptions SourceStackSatisfaction.extend.
