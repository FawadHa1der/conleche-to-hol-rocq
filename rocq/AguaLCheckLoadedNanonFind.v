(** The first persistent anonymous-name probe on the presized heap.
    The checked header and generation reads all return zero. The hash
    places the query at slot 7 of 8, whose value is at word 16. That
    first load takes the empty branch without a second loop iteration. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL
  AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap AguaLConsPresize
  AguaLPresizeFrame AguaLCheckLoadedCapacity AguaLCheckLoadedPresize
  AguaLArenaSlots AguaLArenaFindCode AguaLArenaFindHead AguaLArenaFindLoad
  AguaLArenaNullaryFind AguaCheckerTable AguaCheckerInlinedPart032
  AguaCheckerInlinedProgram.
Import ListNotations X64Words X64CompilerBin AguaL
  AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap AguaLConsPresize
  AguaLPresizeFrame AguaLCheckLoadedCapacity AguaLCheckLoadedPresize
  AguaLArenaSlots AguaLArenaFindCode AguaLArenaFindHead AguaLArenaFindLoad
  AguaLArenaNullaryFind.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedNanonFind.

Lemma nanon_find_definition : AguaCheckerInlinedFn1052 = exactNullaryFind 34.
Proof. reflexivity. Qed.
Lemma nanon_find_lookup :
  lookup AguaCheckerInlinedProgram "nanon_find" = Some (exactNullaryFind 34).
Proof. rewrite <- nanon_find_definition. reflexivity. Qed.
Lemma nanon_home : home nullaryHash (W 8) = W 7.
Proof. vm_compute. reflexivity. Qed.
Lemma nanon_sizes :
  abiSizeZ checkerTable (tier0 34) = 4294967296 /\
  abiSizeZ checkerTable (tier0 1) = 256.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque Nat.pow abiSz abiWords checkerTable AguaCheckerInlinedProgram presized.

(** Use the binary sizes to discharge the checked reads. The proof never
    evaluates the loader's list of 2^32 words. *)
Lemma presized_zero_read input pins a i :
  ~ In a [tier0 5;tier0 28;tier0 30] ->
  U i < abiSizeZ checkerTable a ->
  ld64 (presized input pins) a i = Ok (W 0).
Proof.
  intros Other Bound. unfold ld64. rewrite (header_other (presized_frame input pins) a Other).
  change (checked (getZ (repeat (W 0) (abiSz checkerTable a)) (U i)) = Ok (W 0)).
  rewrite abi_size_binary in Bound.
  assert (N : Z.of_nat (Z.to_nat (U i)) = U i)
    by (apply Z2Nat.id; exact (proj1 (U_range i))).
  assert (Small : (Z.to_nat (U i) < abiSz checkerTable a)%nat).
  { apply Nat2Z.inj_lt. now rewrite N. }
  rewrite <- N, getZ_nat, nth_error_repeat by exact Small. reflexivity.
Qed.

Lemma nanon_reads input pins :
  let m := presized input pins in
  ld64 m (tier0 34) (W 0) = Ok (W 0) /\
  ld64 m (tier0 34) (W 1) = Ok (W 0) /\
  ld64 m (tier0 1) (W 62) = Ok (W 0) /\
  ld64 m (tier0 34) (W 16) = Ok (W 0).
Proof.
  cbn zeta. destruct nanon_sizes as [Slots Controls].
  assert (Slot : ~ In (tier0 34) [tier0 5;tier0 28;tier0 30])
    by (cbn [In]; unfold tier0; intuition discriminate).
  assert (Ctl : ~ In (tier0 1) [tier0 5;tier0 28;tier0 30])
    by (cbn [In]; unfold tier0; intuition discriminate).
  split; [|split; [|split]].
  - apply presized_zero_read; [exact Slot|rewrite Slots; reflexivity].
  - apply presized_zero_read; [exact Slot|rewrite Slots; reflexivity].
  - apply presized_zero_read; [exact Ctl|rewrite Controls; reflexivity].
  - apply presized_zero_read; [exact Slot|rewrite Slots; reflexivity].
Qed.

Definition nanonStart m := State m (localsInit [W 0;nullaryHash]).
Definition nanonReady m := setLoc (headState (nanonStart m) (W 0) (W 0) (W 0)) 7 (W 0).

Lemma nanon_ready_slot m : locals (nanonReady m) 3%nat = W 7.
Proof. exact nanon_home. Qed.
Lemma nanon_ready_address m : loadAddress (nanonReady m) = W 16.
Proof.
  unfold loadAddress. rewrite nanon_ready_slot.
  change (add (W 2) (mul (W 7) (W 2)) = W 16). reflexivity.
Qed.

Local Opaque ld64 nullaryHash.
Lemma nanon_head p k s :
  ld64 (heap s) (tierA 34 (locals s 0)) (W 0) = Ok (W 0) ->
  ld64 (heap s) (tierA 34 (locals s 0)) (W 1) = Ok (W 0) ->
  ld64 (heap s) (tier0 1) (W 62) = Ok (W 0) ->
  step p k (findHead 34) s = Ok (Normal,headState s (W 0) (W 0) (W 0)).
Proof.
  intros Header Offset Generation. unfold findHead. cbn [step evalE bind].
  rewrite Header. cbn [step evalE bind setLoc heap locals Nat.eqb].
  rewrite Offset. cbn [step evalE bind setLoc heap locals Nat.eqb].
  rewrite Generation. reflexivity.
Qed.

Lemma nanon_empty_probe p k s :
  ld64 (heap s) (tierA 34 (locals s 0)) (loadAddress s) = Ok (W 0) ->
  locals s 6%nat = W 0 ->
  step p k (findLoad 34) s =
    Ok (Returned [W 0;W 0;locals s 3;locals s 4],loadState s (W 0)).
Proof.
  intros Slot Generation. unfold findLoad.
  cbn [step evalE bind evalBin setLoc heap locals Nat.eqb]. fold (loadAddress s).
  rewrite Slot. cbn [step evalC evalE bind setLoc heap locals Nat.eqb].
  rewrite Generation. reflexivity.
Qed.

Local Opaque findHead findLoad.
Theorem nanon_find_body p k input pins :
  let m := presized input pins in
  step p k (exactFindBody 34) (nanonStart m) =
    Ok (Returned [W 0;W 0;W 7;W 0],loadState (nanonReady m) (W 0)).
Proof.
  intro m.
  destruct (nanon_reads input pins) as [Header [Offset [Generation Slot]]].
  assert (Read : ld64 (heap (nanonReady m)) (tierA 34 (locals (nanonReady m) 0))
      (loadAddress (nanonReady m)) = Ok (W 0)).
  { rewrite nanon_ready_address. exact Slot. }
  pose proof (nanon_empty_probe p k (nanonReady m) Read eq_refl) as Miss.
  rewrite nanon_ready_slot in Miss.
  assert (Enter : evalC (Compare Ult (Var 4) (Var 2)) (nanonReady m) = Ok true)
    by reflexivity.
  unfold exactFindBody, exactFindLoop, exactFindStep. cbn [step].
  rewrite (nanon_head p k (nanonStart m) Header Offset Generation).
  cbn [bind step evalE]. fold (nanonReady m).
  rewrite Enter. cbn [bind step]. rewrite Miss. reflexivity.
Qed.

Theorem invoke_nanon_find input pins k ls :
  invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    "nanon_find" [W 0;nullaryHash] (State (presized input pins) ls) =
  Ok ([W 0;W 0;W 7;W 0],State (presized input pins) ls).
Proof.
  unfold invoke. rewrite nanon_find_lookup, exec_unroll.
  cbn [body exactNullaryFind heap]. fold (nanonStart (presized input pins)).
  rewrite nanon_find_body. reflexivity.
Qed.

Theorem run_nanon_find input pins k :
  run AguaCheckerInlinedProgram (Datatypes.S k) "nanon_find"
    [W 0;nullaryHash] (presized input pins) =
  Ok ([W 0;W 0;W 7;W 0],presized input pins).
Proof. unfold run. rewrite invoke_nanon_find. reflexivity. Qed.

End AguaLCheckLoadedNanonFind.
Print Assumptions AguaLCheckLoadedNanonFind.nanon_find_lookup.
Print Assumptions AguaLCheckLoadedNanonFind.invoke_nanon_find.
Print Assumptions AguaLCheckLoadedNanonFind.run_nanon_find.
