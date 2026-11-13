(** Concrete name-record observation, including the exact string pool slice.
    No interpretation function is supplied: all three record views are
    defined by actual count/field reads and tier-tagged pool byte reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaNameGraph AguaLArenaNamePoolBytes.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaNameGraph AguaLArenaNamePoolBytes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePhysical.
Definition NameStringRecord m t i (key:word*list nat) :=
  field (constructorSchema CStr) m t i (W 0)=fst key /\
  namePoolBytes m (field (constructorSchema CStr) m t i (W 1))
    (field (constructorSchema CStr) m t i (W 2))=snd key.
Definition NameNumberRecord m t i (key:word*word) :=
  field (constructorSchema CNum) m t i (W 0)=fst key /\
  field (constructorSchema CNum) m t i (W 1)=snd key.
Record NameTierObserved rows m t : Prop := {
  anon_count : U (count (constructorSchema CAnon) m t)=Z.of_nat (List.length (nodes (anonRows rows)));
  str_count : U (count (constructorSchema CStr) m t)=Z.of_nat (List.length (nodes (strRows rows)));
  num_count : U (count (constructorSchema CNum) m t)=Z.of_nat (List.length (nodes (numRows rows)));
  str_record : forall i key,nth_error (nodes (strRows rows)) (Z.to_nat (U i))=Some key -> NameStringRecord m t i key;
  num_record : forall i key,nth_error (nodes (numRows rows)) (Z.to_nat (U i))=Some key -> NameNumberRecord m t i key
}.
Definition NameObserved graph m :=
  negb (eqb (readWord m (tier0 1) (W 1)) (W 0))=nameScratchOpen graph /\
  NameTierObserved (persistentNames graph) m (W 0) /\ NameTierObserved (scratchNames graph) m (W 1).
Definition physicalNameNode m t g i :=
  if g =? 0 then if U i <? U (count (constructorSchema CAnon) m t) then Some NodeAnon else None
  else if g =? 1 then if U i <? U (count (constructorSchema CStr) m t) then
    Some (NodeStr (field (constructorSchema CStr) m t i (W 0))
      (namePoolBytes m (field (constructorSchema CStr) m t i (W 1)) (field (constructorSchema CStr) m t i (W 2)))) else None
  else if g =? 2 then if U i <? U (count (constructorSchema CNum) m t) then
    Some (NodeNum (field (constructorSchema CNum) m t i (W 0)) (field (constructorSchema CNum) m t i (W 1))) else None
  else None.
Local Opaque U W.
Lemma name_record_live A (xs:list A) i a c : U c=Z.of_nat (List.length xs) ->
  nth_error xs (Z.to_nat (U i))=Some a -> (U i <? U c)=true.
Proof.
  intros Count Row; apply Z.ltb_lt; rewrite Count.
  assert (Inside:(Z.to_nat (U i)<List.length xs)%nat).
  { apply nth_error_Some; rewrite Row; discriminate. }
  pose proof (U_range i); lia.
Qed.
Theorem name_node_physical rows m t g i node : NameTierObserved rows m t ->
  nameNodeAt rows g (Z.to_nat (U i))=Some node -> physicalNameNode m t g i=Some node.
Proof.
  intros Obs View; unfold nameNodeAt in View; unfold physicalNameNode; destruct (g =? 0).
  - destruct (nth_error (nodes (anonRows rows)) (Z.to_nat (U i))) as [a|] eqn:Row; [|discriminate].
    rewrite (name_record_live unit (nodes (anonRows rows)) i a _ (anon_count rows m t Obs) Row); exact View.
  - destruct (g =? 1).
    + destruct (nth_error (nodes (strRows rows)) (Z.to_nat (U i))) as [[p s]|] eqn:Row; [|discriminate].
      destruct (str_record rows m t Obs i (p,s) Row) as [Parent Bytes].
      rewrite (name_record_live (word*list nat) (nodes (strRows rows)) i (p,s) _ (str_count rows m t Obs) Row).
      rewrite Parent,Bytes; exact View.
    + destruct (g =? 2); [|discriminate].
      destruct (nth_error (nodes (numRows rows)) (Z.to_nat (U i))) as [[p n]|] eqn:Row; [|discriminate].
      destruct (num_record rows m t Obs i (p,n) Row) as [Parent Number].
      rewrite (name_record_live (word*word) (nodes (numRows rows)) i (p,n) _ (num_count rows m t Obs) Row).
      rewrite Parent,Number; exact View.
Qed.
Print Assumptions name_node_physical.
End AguaLArenaNamePhysical.
