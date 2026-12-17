(** A successful pool_room returns the previous active pointer. Both
    guards precede publication and establish the actual selected-tier
    room even though the allocator itself returns no capacity witness. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLCapacityWords AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontIdGet AguaLFrontPoolRoom AguaLPendingLqPath AguaLPendingPinReadLevel
  AguaLPendingSliceHandoff AguaLPendingSliceTrace AguaLPendingSliceCopies
  AguaLPendingSlicePoolTier AguaLPendingSliceScratch AguaLPendingTempListAfterTier
  AguaLPendingTempListAfterHigh AguaCheckerSourceProgram AguaCheckerSourcePart041.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLCapacityWords AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontIdGet AguaLFrontPoolRoom AguaLPendingLqPath
  AguaLPendingSliceHandoff AguaLPendingSliceTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterReserve.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram abiFuelM invoke exec ld64 set64 add sub W U bound.
Lemma room fuel s n vs t :
  invoke P (exec P fuel) "pool_room" [n] s = Ok (vs,t) ->
  vs = [poolTop (heap s)] /\ PoolRoom (heap s) (poolTop (heap s)) n.
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingSliceCopies.direct_code Run)
    as (flag & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1315] in Body.
  cbn [bind step evalC evalCmp evalE evalArgs heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in Body.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read;
    cbn [bind step evalC evalCmp evalE evalArgs heap locals setHeap setLoc Nat.eqb] in Body;
    [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Value.
  change (poolTop (heap s) = ptr) in Value. subst ptr.
  fold (poolTier (poolTop (heap s))) (poolIndex (poolTop (heap s))) in Body.
  set (m := heap s) in *. set (x := poolTop m) in *.
  cbn [evalBin bind] in Body.
  destruct (U (add x n) <? U x) eqn:Bound; cbn [bind] in Body;[discriminate|].
  destruct (U (len64 m (tierA 0 (poolTier x))) <? U (add (poolIndex x) n)) eqn:Space;
    cbn [bind] in Body;[discriminate|].
  destruct (bound (W 0) (words m (tier0 1)));cbn [bind] in Body;[|discriminate].
  injection Body as Signal Last. subst flag. split;[exact Values|].
  pose proof (AguaLPendingSliceCopies.no_wrap x n Bound) as No.
  apply Z.ltb_ge in Space.
  assert (Order : U (poolIndex x) <= U x).
  { rewrite pool_index_unsigned. apply Z.mod_le; [exact (proj1 (U_range _))|lia]. }
  rewrite add_unsigned,Z.mod_small in Space by
    (pose proof (U_range (poolIndex x));pose proof (U_range n);lia).
  pose proof (observed_length_le (tierA 0 (poolTier x)) m).
  unfold PoolRoom. lia.
Qed.

Definition Reserved top n :=
  poolTier top = W 1 /\ U (poolIndex top) + U n < 1099511627776.
Theorem returned input pins owner k x e s t n :
  AguaLPendingSliceScratch.outside owner = false ->
  AguaLPendingTempListAfterTier.direct owner = true ->
  site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call [x] "pool_room" [e]) s ->
  evalE e s = Ok n ->
  step P (exec P k) (Call [x] "pool_room" [e]) s = Ok (Normal,t) ->
  Reserved (locals t x) n /\ (forall y, Nat.eqb y x = false -> locals t y = locals s y).
Proof.
  intros Hot Direct Path Eval Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & mid & Args & Call & End).
  cbn [evalArgs] in Args. rewrite Eval in Args. cbn [bind] in Args.
  injection Args as Eq. subst args t. destruct (room _ _ _ _ _ Call) as [Values Space].
  subst replies. cbn [setLocs setLoc locals hd]. rewrite Nat.eqb_refl.
  pose proof (AguaLPendingTempListAfterHigh.high input pins _ _ _ _ Path Hot) as Tag.
  pose proof (AguaLPendingTempListAfterTier.capacity input pins _ _ _ _ Path Direct) as Cap.
  split.
  - exact (conj Tag (pool_room_small _ _ _ (proj1 Cap) Space)).
  - intros y Diff. rewrite Diff,(@invoke_locals _ _ _ _ _ _ _ Call). reflexivity.
Qed.
End AguaLPendingTempListAfterReserve.
Print Assumptions AguaLPendingTempListAfterReserve.room
  AguaLPendingTempListAfterReserve.returned.
