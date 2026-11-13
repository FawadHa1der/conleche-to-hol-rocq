(** Finite source ID tables related entry by entry to stored arena handles.
    This relation uses the actual frontend first-match table lookup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Frontend X64Words.
Import ListNotations X64Words.
Unset Implicit Arguments.
Module AguaLFrontDecodedIds.
Definition DecodedIdTable {A:Type} (decode:word->A->Prop) (handles:list (nat*word)) (values:list (nat*A)) :=
  Forall2 (fun x y=>fst x=fst y /\ decode (snd x) (snd y)) handles values.
Theorem decoded_ids_empty A (decode:word->A->Prop) : DecodedIdTable decode [] [].
Proof. constructor. Qed.
Theorem decoded_ids_cons A (decode:word->A->Prop) handles values i h value :
  decode h value -> DecodedIdTable decode handles values ->
  DecodedIdTable decode ((i,h)::handles) ((i,value)::values).
Proof. intros Decoded Rest;constructor;[split;[reflexivity|exact Decoded]|exact Rest]. Qed.
Theorem decoded_ids_get A (decode:word->A->Prop) handles values :
  DecodedIdTable decode handles values -> forall i h,table_get handles i=Some h ->
  exists value,table_get values i=Some value /\ decode h value.
Proof.
  intro Related;induction Related as [|[k h] [j value] hs vs [Same Decoded] Rest IH];intros i found Read.
  - discriminate.
  - cbn [fst snd] in Same,Decoded;subst j;cbn [table_get] in *.
    destruct (Nat.eqb k i) eqn:Equal.
    + inversion Read;subst found;exists value;split;[reflexivity|exact Decoded].
    + exact (IH i found Read).
Qed.
Theorem decoded_ids_get_inverse A (decode:word->A->Prop) handles values :
  DecodedIdTable decode handles values -> forall i value,table_get values i=Some value ->
  exists h,table_get handles i=Some h /\ decode h value.
Proof.
  intro Related;induction Related as [|[k h] [j value] hs vs [Same Decoded] Rest IH];intros i found Read.
  - discriminate.
  - cbn [fst snd] in Same,Decoded;subst j;cbn [table_get] in *.
    destruct (Nat.eqb k i) eqn:Equal.
    + inversion Read;subst found;exists h;split;[reflexivity|exact Decoded].
    + exact (IH i found Read).
Qed.
Theorem decoded_ids_bound A (decode:word->A->Prop) handles values :
  DecodedIdTable decode handles values -> forall i,table_bound handles i=table_bound values i.
Proof.
  intro Related;induction Related as [|[k h] [j value] hs vs [Same Decoded] Rest IH];intro i.
  - reflexivity.
  - cbn [fst] in Same;subst j;unfold table_bound;cbn [table_get].
    destruct (Nat.eqb k i);[reflexivity|exact (IH i)].
Qed.
Theorem decoded_ids_preserve A (decode after:word->A->Prop) handles values :
  (forall h value,decode h value -> after h value) ->
  DecodedIdTable decode handles values -> DecodedIdTable after handles values.
Proof.
  intros Preserve Related;induction Related as [|[k h] [j value] hs vs [Same Decoded] Rest IH].
  - constructor.
  - constructor;[split;[exact Same|apply Preserve;exact Decoded]|exact IH].
Qed.
Print Assumptions decoded_ids_get.
Print Assumptions decoded_ids_bound.
End AguaLFrontDecodedIds.
