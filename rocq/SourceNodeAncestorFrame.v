(** Cached nodes read their parameters at the root ancestor; fresh nodes
    read at the occurrence. Both give the same actual node frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SourceFrame NestedSubstitutionReading SourcePosTree SourceNodeList SourceNodeValuation
  SourceNodeFrameTie SourceNodeValuationExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeAncestorFrame.
Import BlockPositivity OpenTyping.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Theorem reading:forall t,ctxNumParams ctx<=length xs->
  (SourcePosTree.ancestor t=SourcePosTree.occurrence t\/SourcePosTree.ancestor t=[])->
  Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t))->
  SourceNodeList.nodeFrame C M H cval env ctx phi base xs t=
    HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(hiAt ctx(length(SourcePosTree.ancestor t)))
      (SourceNodeValuation.trueVal C M H cval env phi ctx base xs(SourcePosTree.ancestor t))(keyArgs(SourcePosTree.key t)))base.
Proof.
  intros t count reset frames;unfold SourceNodeList.nodeFrame.
  rewrite(SourceNodeFrameTie.lower_frame C M H TupleExt cval env ctx phi base xs _ count).
  unfold NestedSubstitutionReading.readValues;f_equal;apply map_ext_in;intros e inside.
  pose proof(proj1(Forall_forall _ _)frames e inside)as framed.
  destruct reset as[equal|equal];[rewrite equal;reflexivity|rewrite equal in framed|-*].
  pose proof(SourceNodeValuationExtension.reading C M H cval env phi ctx base xs(SourcePosTree.occurrence t)[]e framed)as same.
  rewrite app_nil_r in same;exact same.
Qed.
End Frame.
End SourceNodeAncestorFrame.
Print Assumptions SourceNodeAncestorFrame.reading.
