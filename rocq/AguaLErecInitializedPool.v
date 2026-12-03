(** Source-only draft: derive the EREC size bound from the actual ABI loader,
    retain it through arbitrary successful source calls, and identify the
    empty initial live prefix. No physical heap correspondence is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLCapacity.
From ConLeche Require Import AguaLCapacityStage.
From ConLeche Require Import AguaLCapacityLoader.
From ConLeche Require Import AguaLCapacityPreserved.
From ConLeche Require Import AguaLErecAllocMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiInitialHeap
 AguaLCapacity AguaLCapacityStage AguaLCapacityLoader AguaLCapacityPreserved AguaLErecAllocMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecInitializedPool.
Definition erecSlots := [CapacitySlot (tier0 136) false].
Lemma pool_fit m : CapacityFits erecSlots m <-> PoolSmall m.
Proof.
 unfold CapacityFits,erecSlots,PoolSmall;cbn[map capacityArray].
 split;[intro Fit;apply Fit;left;reflexivity|].
 intros Small a [<-|[]];exact Small.
Qed.
Theorem initial_pool t input pins : abiTabOk t=true -> PoolSmall(initialHeap t input pins).
Proof.
 intro Checked;apply (proj1(pool_fit(initialHeap t input pins))).
 exact(initial_capacity_fit t input pins erecSlots Checked).
Qed.
Theorem call_pool p fuel name args s values final :
 invoke p(exec p fuel)name args s=Ok(values,final)->
 PoolSmall(heap s)->PoolSmall(heap final).
Proof.
 intros Run Small;apply (proj1(pool_fit(heap final))).
 exact(@capacity_fit_call_preserved erecSlots p fuel name args s values final Run
  (proj2(pool_fit(heap s))Small)).
Qed.
Theorem loaded_call_pool t input pins mode value p fuel name args initialLocals values final :
 abiTabOk t=true ->
 invoke p(exec p fuel)name args
  (State(setGlobal(initialHeap t input pins)mode value)initialLocals)=Ok(values,final)->
 PoolSmall(heap final).
Proof.
 intros Checked Run;eapply call_pool;[exact Run|].
 change(PoolSmall(initialHeap t input pins));exact(initial_pool t input pins Checked).
Qed.
Lemma repeat_zero_read n index : getD(W 0)(repeat(W 0)n)index=W 0.
Proof.
 revert index;induction n as[|n IH];intro index;[reflexivity|].
 unfold getD;cbn[repeat getZ].
 destruct(Z.eqb index 0);[reflexivity|].
 destruct(0<?index);[exact(IH(index-1))|reflexivity].
Qed.
Theorem initial_top t input pins : readWord(initialHeap t input pins)(tier0 1)(W 129)=W 0.
Proof. unfold readWord;apply repeat_zero_read. Qed.
Theorem initial_live_prefix_empty t input pins query :
 ~ U query<U(readWord(initialHeap t input pins)(tier0 1)(W 129)).
Proof. rewrite initial_top;change(U(W 0))with 0;pose proof(U_range query);lia. Qed.
End AguaLErecInitializedPool.
Print Assumptions AguaLErecInitializedPool.loaded_call_pool.
