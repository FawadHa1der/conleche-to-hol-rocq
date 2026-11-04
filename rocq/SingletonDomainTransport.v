(** The mixed singleton field condition is preserved by the proved
    dependent domain reading relation. Index membership is transported
    separately by exact syntax, not inferred from semantic type equality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono NormalTelescopeDomains IndexedSingletonFields.
Import ListNotations.
Unset Implicit Arguments.
Module SingletonDomainTransport.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma field_read:forall fs gs source target,NormalTelescopeDomains.TypedReads cval env phi source target fs gs->
  forall xs,HoleMonotonicity.SpineFit cval env phi source fs xs->forall i,i<length fs->
  interp cval env phi(HoleMonotonicity.consList(firstn i xs)target)(nth i gs(ESort LZero))=
  interp cval env phi(HoleMonotonicity.consList(firstn i xs)source)(nth i fs(ESort LZero)).
Proof.
  induction fs;intros[|g gs]source target hr[|x xs]hf i hi;try contradiction;try(cbn[length]in hi;lia).
  destruct hr as[he hr];destruct hf as[hx hf];destruct i;[exact he|].
  change(interp cval env phi(HoleMonotonicity.consList(firstn i xs)(push x target))(nth i gs(ESort LZero))=
    interp cval env phi(HoleMonotonicity.consList(firstn i xs)(push x source))(nth i fs(ESort LZero))).
  apply(IHfs gs _ _ (hr x hx)xs hf i);cbn[length]in hi;lia.
Qed.
Theorem determines:forall fs gs source target results declared,
  length fs=length gs->NormalTelescopeDomains.TypedReads cval env phi source target fs gs->
  IndexedSingletonFields.Determines C M H cval env phi target gs declared->
  (forall i,i<length fs->In(EBVar(length fs-1-i))declared->In(EBVar(length fs-1-i))results)->
  IndexedSingletonFields.Determines C M H cval env phi source fs results.
Proof.
  intros fs gs source target results declared hl hr hd hi i hib.
  destruct(hd i ltac:(lia))as[hp|hin].
  - left;intros xs hf;change(interp cval env phi(HoleMonotonicity.consList(firstn i xs)source)(nth i fs(ESort LZero)) ∈ˢ P.prop C M).
    rewrite <-(field_read fs gs source target hr xs hf i hib);apply hp.
    exact(proj1(NormalTelescopeDomains.fit_transfer cval env phi fs gs source target hr xs)hf).
  - right;apply(hi i hib);rewrite hl;exact hin.
Qed.
End Transfer.
End SingletonDomainTransport.
Print Assumptions SingletonDomainTransport.determines.
