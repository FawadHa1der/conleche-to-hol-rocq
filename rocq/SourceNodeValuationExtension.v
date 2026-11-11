(** Reading a term scoped before newly pushed holes is unchanged in the
    concrete read-back valuation. Its finite extension is derived from
    the actual stack, without an assumed environment equation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono FlatPosMono FlatFieldTelescope SourceFrame SourceHoleSatisfaction SourceNodeValuation SourceNodeValuationStep.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeValuationExtension.
Import BlockPositivity OpenTyping.
Section Extension.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Lemma values:forall extra occ,exists vs,length vs=length extra /\
  trueVal(extra++occ)=HoleMonotonicity.consList vs(trueVal occ).
Proof.
  induction extra as[|h extra ih];intro occ.
  - exists[];split;reflexivity.
  - destruct(ih occ)as[vs[size equal]].
    exists(vs++[SourceNodeValuation.imageValue C M H cval env phi ctx base xs(h::(extra++occ))(hiAt ctx(length(extra++occ)))]).
    split;[rewrite length_app;cbn[length];lia|].
    cbn[List.app];rewrite SourceNodeValuationStep.trueVal_step,equal,<-FlatFieldTelescope.consList_append;reflexivity.
Qed.
Theorem reading:forall extra occ e,SourceFrame.Frame(hiAt ctx(length occ))e->
  interp cval env phi(trueVal(extra++occ))(readAt(hiAt ctx(length(extra++occ)))e)=
  interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))e).
Proof.
  intros extra occ e framed;destruct(values extra occ)as[vs[size equal]].
  rewrite equal;replace(hiAt ctx(length(extra++occ)))with(hiAt ctx(length occ)+length vs)
    by(rewrite size,length_app;unfold hiAt;lia).
  apply SourceHoleSatisfaction.lift_read;exact framed.
Qed.
Theorem typing:forall extra occ e,SourceFrame.Frame(hiAt ctx(length occ))e->
  FlatPositivityMono.TypeAt cval env phi(trueVal occ)(hiAt ctx(length occ))e->
  FlatPositivityMono.TypeAt cval env phi(trueVal(extra++occ))(hiAt ctx(length(extra++occ)))e.
Proof.
  intros extra occ e framed typed;destruct(values extra occ)as[vs[size equal]].
  rewrite equal;replace(hiAt ctx(length(extra++occ)))with(hiAt ctx(length occ)+length vs)
    by(rewrite size,length_app;unfold hiAt;lia).
  apply SourceHoleSatisfaction.lift_type;assumption.
Qed.
End Extension.
End SourceNodeValuationExtension.
Print Assumptions SourceNodeValuationExtension.typing.
