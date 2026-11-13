(** The actual heap determines the complete finite name readback, including
    missing rows. The logical graph is proved equivalent in both directions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta AguaLArenaLevelPhysical AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePhysicalView AguaLArenaNameDenotation.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta AguaLArenaLevelPhysical AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePhysicalView AguaLArenaNameDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameMemoryReadback.
Local Opaque U W.
Lemma name_record_absent A (xs:list A) i c : U c=Z.of_nat (List.length xs) ->
  nth_error xs (Z.to_nat (U i))=None -> (U i <? U c)=false.
Proof.
  intros Count Absent; apply nth_error_None in Absent; apply Z.ltb_ge; rewrite Count.
  pose proof (U_range i); lia.
Qed.
Theorem name_node_readback rows m t g i : NameTierObserved rows m t ->
  physicalNameNode m t g i=nameNodeAt rows g (Z.to_nat (U i)).
Proof.
  intro Obs; unfold physicalNameNode,nameNodeAt; destruct (g =? 0).
  - destruct (nth_error (nodes (anonRows rows)) (Z.to_nat (U i))) as [a|] eqn:Row.
    + rewrite (name_record_live unit _ i a _ (anon_count rows m t Obs) Row); reflexivity.
    + rewrite (name_record_absent unit _ i _ (anon_count rows m t Obs) Row); reflexivity.
  - destruct (g =? 1).
    + destruct (nth_error (nodes (strRows rows)) (Z.to_nat (U i))) as [[p s]|] eqn:Row.
      * destruct (str_record rows m t Obs i (p,s) Row) as [Parent Bytes].
        rewrite (name_record_live (word*list nat) _ i (p,s) _ (str_count rows m t Obs) Row),Parent,Bytes; reflexivity.
      * rewrite (name_record_absent (word*list nat) _ i _ (str_count rows m t Obs) Row); reflexivity.
    + destruct (g =? 2); [|reflexivity].
      destruct (nth_error (nodes (numRows rows)) (Z.to_nat (U i))) as [[p n]|] eqn:Row.
      * destruct (num_record rows m t Obs i (p,n) Row) as [Parent Number].
        rewrite (name_record_live (word*word) _ i (p,n) _ (num_count rows m t Obs) Row),Parent,Number; reflexivity.
      * rewrite (name_record_absent (word*word) _ i _ (num_count rows m t Obs) Row); reflexivity.
Qed.
Theorem name_view_readback graph m h : NameObserved graph m -> physicalNameView m h=nameView graph h.
Proof.
  intro Obs; unfold physicalNameView,nameView; rewrite (proj1 Obs).
  destruct (U h <? hmodulus); [|reflexivity].
  destruct (isWide (@decode NameKind h)) eqn:Shape; cbn [negb andb]; [reflexivity|].
  destruct ((tier (@decode NameKind h) =? 0) || nameScratchOpen graph); [|reflexivity].
  destruct (narrow_field_bounds NameKind (decode h) Shape) as [G [T I]].
  assert (TW:U (W (tier (@decode NameKind h)))=tier (@decode NameKind h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  assert (IW:U (W (index (@decode NameKind h)))=index (@decode NameKind h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  pose proof (observed_name_tier graph m (W (tier (@decode NameKind h))) Obs ltac:(rewrite TW; lia)) as Rows.
  rewrite TW in Rows.
  rewrite (name_node_readback _ _ _ _ _ Rows),IW; reflexivity.
Qed.
Fixpoint denoteMemoryName m fuel h : option nameTree := match fuel with
| O=>None
| Datatypes.S rest=>match physicalNameView m h with
  | None=>None
  | Some NodeAnon=>Some NameAnon
  | Some (NodeStr p s)=>option_map (fun parent=>NameStr parent s) (denoteMemoryName m rest p)
  | Some (NodeNum p n)=>option_map (fun parent=>NameNum parent (Z.to_nat (U n))) (denoteMemoryName m rest p)
  end
end.
Theorem name_memory_readback graph m : NameObserved graph m -> forall fuel h,
  denoteMemoryName m fuel h=denoteName graph fuel h.
Proof.
  intros Obs fuel; induction fuel as [|fuel IH]; intro h; [reflexivity|].
  cbn [denoteMemoryName denoteName]; rewrite (name_view_readback graph m h Obs).
  destruct (nameView graph h) as [[|p s|p n]|]; try reflexivity; rewrite IH; reflexivity.
Qed.
Print Assumptions name_view_readback.
Print Assumptions name_memory_readback.
End AguaLArenaNameMemoryReadback.
