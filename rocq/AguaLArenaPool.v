(** Tier-tagged pool observations and PoolOK from pinned Arena/Pool.lean.
    The virtual address cap records both physical arrays' size restriction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame
  AguaLArenaInitialStore.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame
  AguaLArenaInitialStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPool.
Definition poolTop m := readWord m (tier0 1) (W 0).
Definition poolSavedTop m := readWord m (tier0 62) (W 0).
Definition poolTier x := evalBin BShr x (W 40).
Definition poolIndex x := evalBin BAnd x (W 1099511627775).
Definition poolRead m x := readWord m (tierA 0 (poolTier x)) (poolIndex x).
Definition poolStore m x v := set64 m (tierA 0 (poolTier x)) (poolIndex x) v.
Definition PoolSmall m := Z.of_nat (List.length (words m (tier0 0)))<1099511627776 /\
  Z.of_nat (List.length (words m (Tiered 0 true)))<1099511627776.
Definition poolCapacity m :=
  if (Z.of_nat (List.length (words m (tier0 0)))<?1099511627776) &&
    (Z.of_nat (List.length (words m (Tiered 0 true)))<?1099511627776)
  then 2199023255551 else wordModulus.
Definition PoolOK m :=
  0<Z.of_nat (List.length (words m (tier0 1))) /\ poolCapacity m<9223372036854775808 /\
  U (poolTop m)<=poolCapacity m /\
  (U (poolTop m)<1099511627776 \/ U (poolSavedTop m)<=Z.of_nat (List.length (words m (tier0 0)))) /\
  U (poolIndex (poolTop m))<=Z.of_nat (List.length (words m (tierA 0 (poolTier (poolTop m))))).
Lemma pool_capacity_small m : PoolSmall m -> poolCapacity m=2199023255551.
Proof. intros [Low High]; unfold poolCapacity; rewrite (proj2 (Z.ltb_lt _ _) Low),(proj2 (Z.ltb_lt _ _) High); reflexivity. Qed.
Lemma pool_zero_index : poolIndex (W 0)=W 0. Proof. reflexivity. Qed.
Lemma pool_zero_tier : poolTier (W 0)=W 0. Proof. reflexivity. Qed.
Local Opaque U W poolIndex poolTier.
Theorem pool_zero m : PoolSmall m -> 0<Z.of_nat (List.length (words m (tier0 1))) ->
  poolTop m=W 0 -> PoolOK m.
Proof.
  intros Small Ctl Top; unfold PoolOK; rewrite (pool_capacity_small m Small),Top,pool_zero_index,zero_unsigned.
  split; [exact Ctl|split; [lia|split; [lia|split; [left; lia|lia]]]].
Qed.
Theorem presized_pool slots input pins size mode value byteArray app lam all :
  app<>1%nat -> lam<>1%nat -> all<>1%nat ->
  CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  PoolOK (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray app lam all).
Proof.
  intros App Lam All [_ [Ctl [_ [_ [Low High]]]]].
  pose proof (presize_tables_header_frame (setGlobal (loadHeap input pins size) mode value) byteArray app lam all) as Frame.
  apply pool_zero.
  - unfold PoolSmall; rewrite !(header_sizes Frame); split; assumption.
  - rewrite (header_sizes Frame); lia.
  - unfold poolTop; apply presized_read_untouched,control_outside; assumption.
Qed.
Print Assumptions presized_pool.
End AguaLArenaPool.
