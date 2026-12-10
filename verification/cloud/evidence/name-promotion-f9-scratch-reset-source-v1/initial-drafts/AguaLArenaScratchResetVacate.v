(** Actual successful execution of every wrap vacate block.  No TierLayout,
    capacity, success-totality, or reset-postcondition premise is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource
  AguaLMapState AguaLMapExec AguaLArenaMemory AguaLArenaSlots
  AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop AguaLArenaGrowZeroState
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource
  AguaLMapState AguaLMapExec AguaLArenaMemory AguaLArenaSlots
  AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop AguaLArenaGrowZeroState
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetVacate.
Lemma scratch_load_value m a i v : ld64 m a i=Ok v -> readWord m a i=v.
Proof.
  unfold ld64,checked,readWord,getD.
  destruct (getZ (words m a) (U i)); [intro H; now inversion H|discriminate].
Qed.

(* On the three used locals this permutation equals (+1).  Unlike (+1), it
   also names the untouched parameter as source local 1, so map_exec_success
   provides its frame without assuming a semantic callback. *)
Definition scratchVacRename x := match x with
  | 0 => 1 | 1 => 0 | 7 => 8 | 8 => 9 | 9 => 7 | _ => x
  end%nat.
Definition scratchVacInverse x := match x with
  | 0 => 1 | 1 => 0 | 7 => 9 | 8 => 7 | 9 => 8 | _ => x
  end%nat.
Lemma scratch_vac_inverse x : scratchVacInverse (scratchVacRename x)=x.
Proof. do 10 (destruct x as [|x]; [reflexivity|]); reflexivity. Qed.
Lemma scratch_vac_rename_injective : Injective scratchVacRename.
Proof.
  intros x y Eq; apply (f_equal scratchVacInverse) in Eq.
  now rewrite !scratch_vac_inverse in Eq.
Qed.
Lemma scratch_vac_shift sa : mapS Datatypes.S (scratchVacB sa)=
  mapS scratchVacRename (scratchVacB sa).
Proof. reflexivity. Qed.

Local Opaque U W add sub growZeroLoop.
Theorem scratch_vac_block p fuel sa s r t :
  exec p fuel (scratchVacB sa) s=Ok(r,t) ->
  r=Normal /\ heap t=scratchVacMemory sa (heap s) /\ locals t 1=locals s 1.
Proof.
  intro Run; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (scratchVacB sa) s=Ok(r,t)) in Run.
  cbn [scratchVacB step evalE bind setLoc heap locals] in Run.
  destruct (ld64 (heap s) (tierA sa (W 1)) (W 1)) as [offset|error] eqn:Offset;
    cbn [bind evalBin setLoc heap locals] in Run; [|discriminate].
  destruct (ld64 (heap s) (tierA sa (W 1)) (W 0)) as [header|error] eqn:Header;
    cbn [bind evalBin setLoc heap locals] in Run; [|discriminate].
  set (ready := setLoc (setLoc (setLoc s 0 (W 1)) 7 (add offset (W 2)))
    8 (evalBin BShr (add header (W 8)) (W 2))).
  change (exec p (Datatypes.S fuel) (growZeroLoop sa) ready=Ok(r,t)) in Run.
  destruct (grow_zero_loop p (Datatypes.S fuel) sa ready r t Run) as [Signal State].
  subst r t; split; [reflexivity|]; split.
  - rewrite scratch_zero_iterations_heap.
    unfold scratchVacMemory,slotStart,slotOffset,slotCount.
    rewrite (scratch_load_value _ _ _ _ Offset),(scratch_load_value _ _ _ _ Header).
    reflexivity.
  - rewrite zero_iterations_other by discriminate; reflexivity.
Qed.

Theorem scratch_shifted_vac_block p fuel sa s r t :
  exec p fuel (mapS Datatypes.S (scratchVacB sa)) s=Ok(r,t) ->
  r=Normal /\ heap t=scratchVacMemory sa (heap s) /\ locals t 0=locals s 0.
Proof.
  intro Run; rewrite scratch_vac_shift in Run.
  destruct (map_exec_success p fuel scratchVacRename (scratchVacB sa) s r t
    scratch_vac_rename_injective Run) as [source [Source [Heap Locals]]].
  destruct (scratch_vac_block p fuel sa (pullLocals scratchVacRename s) r source Source)
    as [Signal [Memory Parameter]].
  split; [exact Signal|]; split.
  - rewrite <-Heap; exact Memory.
  - specialize (Locals 1%nat); cbn [scratchVacRename] in Locals.
    rewrite <-Locals; exact Parameter.
Qed.

Theorem scratch_vac_all p fuel arrays s r t :
  step p (exec p fuel) (mapS Datatypes.S (scratchVacS arrays)) s=Ok(r,t) ->
  r=Normal /\ heap t=scratchVacList arrays (heap s) /\ locals t 0=locals s 0.
Proof.
  revert s r t; induction arrays as [|sa rest IH]; intros s r t Run.
  - cbn [scratchVacS mapS step] in Run; inversion Run; subst; repeat split; reflexivity.
  - cbn [scratchVacS mapS step] in Run.
    destruct (step p (exec p fuel) (mapS Datatypes.S (scratchVacB sa)) s)
      as [[signal mid]|error] eqn:Block; cbn [bind] in Run; [|discriminate].
    change (exec p (Datatypes.S fuel) (mapS Datatypes.S (scratchVacB sa)) s=
      Ok(signal,mid)) in Block.
    destruct (scratch_shifted_vac_block p (Datatypes.S fuel) sa s signal mid Block)
      as [Signal [Memory Parameter]]; subst signal.
    destruct (IH mid r t Run) as [Signal [Tail Frame]].
    split; [exact Signal|]; split.
    + cbn [scratchVacList]; now rewrite Tail,Memory.
    + now rewrite Frame,Parameter.
Qed.
End AguaLArenaScratchResetVacate.
Print Assumptions AguaLArenaScratchResetVacate.scratch_vac_all.
