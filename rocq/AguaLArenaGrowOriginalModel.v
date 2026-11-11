(** The whole-growth result agrees with the pinned model's incoming scratch
    generation. Clearing cannot change CTL because it writes only its slot array. *)
From Stdlib Require Import ZArith.ZArith Lists.List.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaGrowZeroCode AguaLArenaGrowClearModel AguaLArenaGrowTail AguaLArenaGrowComplete.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowZeroCode AguaLArenaGrowClearModel AguaLArenaGrowTail AguaLArenaGrowComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowOriginalModel.
Local Opaque U W add mul sub.
Lemma zero_stores_other sa offsets m tier x a q : a<>tierA sa tier ->
  readWord (zeroStoresMem sa m tier x offsets) a q=readWord m a q.
Proof.
  intro Other; revert m; induction offsets as [|i rest IH]; intro m; [reflexivity|].
  cbn [zeroStoresMem]; rewrite IH,read_word_set64_other by exact Other; reflexivity.
Qed.
Lemma zero_blocks_other sa tier cursor n m a q : a<>tierA sa tier ->
  readWord (zeroBlocks sa tier cursor n m) a q=readWord m a q.
Proof.
  intro Other; revert cursor m; induction n as [|n IH]; intros cursor m; [reflexivity|].
  cbn [zeroBlocks]; rewrite IH,zero_stores_other by exact Other; reflexivity.
Qed.
Theorem clear_memory_other sa tier m a q : a<>tierA sa tier -> readWord (clearMemory sa tier m) a q=readWord m a q.
Proof. intro Other; unfold clearMemory; rewrite zero_blocks_other,read_word_set64_other by exact Other; reflexivity. Qed.
Theorem clear_memory_generation sa tier m : sa<>1%nat ->
  readWord (clearMemory sa tier m) (tier0 1) (W 62)=readWord m (tier0 1) (W 62).
Proof.
  intro Other; apply clear_memory_other; intro Same; apply (f_equal arr) in Same; cbn [tier0 tierA arr] in Same; congruence.
Qed.
Definition growModel sa kind tier m :=
  let n:=slotCount sa m tier in let off:=slotOffset sa m tier in
  if U (sub (len64 m (tierA sa tier)) (W 2))<?U (add off (mul (mul n (W 2)) (W 2))) then None else
  afterClear kind (tierA sa tier) (mul n (W 2)) n (add off (W 2))
    (mul (readWord m (tier0 1) (W 62)) tier) (clearMemory sa tier m).
Theorem grow_original_model sa kind tier m : sa<>1%nat -> growMemory sa kind tier m=growModel sa kind tier m.
Proof.
  intro Other; unfold growMemory,growModel; destruct (U (sub (len64 m (tierA sa tier)) (W 2))<?
    U (add (slotOffset sa m tier) (mul (mul (slotCount sa m tier) (W 2)) (W 2))));
    [reflexivity|rewrite clear_memory_generation by exact Other; reflexivity].
Qed.
Theorem grow_original_success p fuel schema kind s r t : SchemaWF schema -> TierLayout schema (heap s) (locals s 0) ->
  step p (exec p fuel) (growCode (slotArray schema) kind) s=Ok (r,t) ->
  r=Normal /\ growModel (slotArray schema) kind (locals s 0) (heap s)=Some (heap t) /\ GrowFrame s t.
Proof.
  intros WF Layout Run; destruct (grow_complete_success p fuel schema kind s r t Layout Run) as [Signal [Model Frame]].
  rewrite grow_original_model in Model by exact (slots_ctl_distinct schema WF); repeat split; assumption.
Qed.
Print Assumptions grow_original_success.
End AguaLArenaGrowOriginalModel.
