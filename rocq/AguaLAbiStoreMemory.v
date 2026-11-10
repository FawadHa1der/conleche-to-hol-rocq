(** Concrete byte-memory meaning of the ABI's consecutive stores and the
    ownership needed to execute them. No interpreter premise is hidden in
    these representation definitions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64RegFrame X64FullFrame
  AguaLAbiStores AguaLAbiStoreStep.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64RegFrame X64FullFrame AguaLAbiStores AguaLAbiStoreStep.
Set Implicit Arguments.
Module AguaLAbiStoreMemory.
Definition setupCell (registers:reg->word) off := W (U (registers R8)+Z.of_nat off).
Fixpoint setupMemory registers off values m := match values with
| []=>m|v::vs=>setupMemory registers (off+8)%nat vs
    (store 8 m (setupCell registers off) (U (setupValueOf registers v))) end.
Definition SetupOwned off (values:list setupValue) d := forall i,(i<List.length values)%nat ->
  exists old,load 8 (dmem d) (setupAddress d (off+8*i)%nat)=Some old.
Record SetupStoresResult off values before after : Prop := {
  setup_stores_regs : forall r,r<>RAX -> regs after r=regs before r;
  setup_stores_zmms : zmms after=zmms before;
  setup_stores_memory : dmem after=setupMemory (regs before) off values (dmem before)
}.
Lemma setup_value_frame (a b:reg->word) v : (forall r,r<>RAX -> a r=b r) -> noRax v ->
  setupValueOf a v=setupValueOf b v.
Proof. intros Registers NoRax; destruct v; cbn [setupValueOf noRax] in *;
  [apply Registers,NoRax|reflexivity|rewrite Registers by discriminate; reflexivity]. Qed.
Lemma setup_memory_registers a b off values m : (forall r,r<>RAX -> a r=b r) -> Forall noRax values ->
  setupMemory a off values m=setupMemory b off values m.
Proof.
  intros Registers NoRax; revert off m; induction NoRax as [|v values Safe Rest IH]; intros off m; [reflexivity|].
  cbn [setupMemory]; rewrite (setup_value_frame a b v Registers Safe).
  unfold setupCell; rewrite (Registers R8 ltac:(discriminate)); apply IH.
Qed.
Theorem setup_owned_tail off v values d ready : SetupOwned off (v::values) d -> SetupStored off v d ready ->
  SetupOwned (off+8)%nat values ready.
Proof.
  intros Own Stored i Index; pose proof (setup_store_frame Stored) as Frame.
  unfold setupAddress; rewrite (full_regs Frame R8) by discriminate.
  replace (off+8+8*i)%nat with (off+8*Datatypes.S i)%nat by lia.
  rewrite (setup_store_memory Stored); eapply ownership_load; [apply store_ownership|apply Own; cbn [List.length]; lia].
Qed.
Theorem setup_stores_owned registers off values m : PreservesOwnership m (setupMemory registers off values m).
Proof.
  revert off m; induction values as [|v values IH]; intros off m; [apply ownership_refl|].
  cbn [setupMemory]; eapply ownership_trans; [apply store_ownership|apply IH].
Qed.
Print Assumptions setup_owned_tail.
End AguaLAbiStoreMemory.
