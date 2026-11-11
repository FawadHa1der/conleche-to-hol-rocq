(** A class whose parameter values match a node's checked read-back has
    exactly the node's true frame. The nested substitution valuation and
    the lower environment are computed, not supplied as a semantic kit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockPositivity BlockRecursor OpenTyping HoleMono CtorReturn GeneratedPrefixClosed
  NestedPosDeriv SourcePosTree SourceNodeReadback SourceNodeValuation SourceNodeList SourceTargetClasses.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeFrameTie.
Import BlockPositivity BlockRecursors OpenTyping.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Theorem lower_frame:forall occ,ctxNumParams ctx<=length xs->
  (fun j=>SourceNodeValuation.trueVal C M H cval env phi ctx base xs occ(j+hiAt ctx(length occ)))=base.
Proof.
  intros occ bound;apply TupleExt;intro j;unfold SourceNodeValuation.trueVal.
  rewrite ConstructorReturnReading.consList_high by(rewrite SourceNodeValuation.values_length by exact bound;lia).
  rewrite SourceNodeValuation.values_length by exact bound;replace(j+hiAt ctx(length occ)-hiAt ctx(length occ))with j by lia;reflexivity.
Qed.
Theorem readback_frame:forall t,ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack(SourcePosTree.occurrence t)->
  Forall(fun e=>fvarRange e<=hiAt ctx(length(SourcePosTree.occurrence t)) /\bvarBound e=0)(keyArgs(SourcePosTree.key t))->
  SourceNodeList.nodeFrame C M H cval env ctx phi base xs t=
    HoleMonotonicity.consList
      (map(fun e=>interp cval env phi(HoleMonotonicity.consList xs base)(readAt(length xs)e))
        (map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t))))base.
Proof.
  intros t bound parameters stack scoped;unfold SourceNodeList.nodeFrame;rewrite lower_frame by exact bound.
  rewrite map_map;f_equal;apply map_ext_in;intros e member;symmetry.
  destruct(proj1(Forall_forall _ _)scoped e member)as[range closed].
  exact(SourceNodeValuation.readback_value C M H cval env phi ctx base xs
    (SourcePosTree.occurrence t)e bound parameters stack range closed).
Qed.
Theorem class_frame:forall p out c t,majorMember(SourceTargetClasses.major out c)=None->
  length xs=InductiveBlocks.rulePrefixAt p c->ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack(SourcePosTree.occurrence t)->
  Forall(fun e=>fvarRange e<=hiAt ctx(length(SourcePosTree.occurrence t)) /\bvarBound e=0)(keyArgs(SourcePosTree.key t))->
  SourceTargetClasses.keyValues C M H cval env p out phi base xs c=
    map(fun e=>interp cval env phi(HoleMonotonicity.consList xs base)(readAt(InductiveBlocks.rulePrefixAt p c)e))
      (map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t)))->
  SourceTargetClasses.frame C M H cval env p out phi base xs c=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t.
Proof.
  intros p out c t none count bound parameters stack scoped matched.
  rewrite(SourceTargetClasses.outside_frame C M H cval env p out phi base TupleExt xs c none count),
    (readback_frame t bound parameters stack scoped),matched,count;reflexivity.
Qed.
End Frame.
End SourceNodeFrameTie.
Print Assumptions SourceNodeFrameTie.class_frame.
