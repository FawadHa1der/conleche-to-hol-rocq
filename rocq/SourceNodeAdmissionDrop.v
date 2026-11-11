(** Dropping an actual ancestor stack preserves full admission at a
    cached node with an empty stack. No new semantic hypothesis is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  OpenTyping HoleMono SpineModel CtorReturn NestedPosDeriv StoredLfpDatum SourcePosTree SourceNodeAdmissible
  SourceVariableBindings SourceStackBindings NestedContextPrefix SourceNodeValuation SourceNodeValuationExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeAdmissionDrop.
Import BlockPositivity NestedPositivity OpenTyping.
Section Drop.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation Val:=(SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Theorem checked:forall owner G prog sigma,Val owner G prog sigma->forall owner',
  Val owner' G[](fun q=>sigma(q+length prog)).
Proof.
  intros owner G prog sigma accepted owner';destruct accepted as[sat agree members frames].
  assert(tail:forall q,trueVal prog(q+length prog)=trueVal[]q).
  { destruct(SourceNodeValuationExtension.values C M H cval env phi ctx base xs prog[])as[vs[size equal]].
    rewrite app_nil_r in equal;intros q;rewrite equal,<-size,ConstructorReturnReading.consList_high by lia.
    replace(q+length vs-length vs)with q by lia;reflexivity. }
  constructor.
  - rewrite SourceStackBindings.empty.
    pose proof(NestedContextPrefix.satisfied cval env phi(SourceStackBindings.vars ctx root prog)(length root)sigma
      ltac:(rewrite SourceStackBindings.length_vars;lia)sat)as dropped.
    rewrite SourceStackBindings.root_prefix,SourceStackBindings.length_vars in dropped.
    replace(length root+length prog-length root)with(length prog)in dropped by lia;exact dropped.
  - intros q outside;cbn[length];rewrite <-tail;apply agree;intro hole;apply outside.
    unfold HoleMonotonicity.closedHoles,hiAt in *;cbn[length]in *;lia.
  - intros m bound is size y element.
    assert(index:hiAt ctx 0-1-(ctxNumParams ctx+m)+length prog=hiAt ctx(length prog)-1-(ctxNumParams ctx+m))by(unfold hiAt;lia).
    change(P.mem C y(SpineModel.apps(sigma(hiAt ctx 0-1-(ctxNumParams ctx+m)+length prog))is))in element.
    rewrite index in element;destruct(members m bound is size y element)as[good off];split;[exact good|intro outside].
    cbn[length];rewrite <-tail,index;exact(off outside).
  - intros i h found;destruct i;discriminate.
Qed.
End Drop.
End SourceNodeAdmissionDrop.
Print Assumptions SourceNodeAdmissionDrop.checked.
