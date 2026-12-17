(** A nonempty slice must have had its last cell read by lit_hash.
    Both actual backing arrays have length strictly below 2^40.
    Consequently the checked sum cannot equal the next tier boundary. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolHash
  AguaLArenaSlots AguaLArenaStringReadCode AguaLArenaLitHashStep
  AguaLArenaGrowHash AguaLArenaPoolResolve AguaLFrontPoolAppendFrame
  AguaLArenaUniverseListInternCode AguaLPendingSliceIntern AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolHash
  AguaLArenaSlots AguaLArenaStringReadCode AguaLArenaLitHashStep
  AguaLArenaGrowHash AguaLArenaPoolResolve AguaLFrontPoolAppendFrame
  AguaLArenaUniverseListInternCode AguaLPendingSliceIntern.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiLast.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add ld64.
Lemma last k s r t :
  HashResolved s -> PoolSmall (heap s) -> U (locals s 2) < U (locals s 1) ->
  exec P k litHashLoop s = Ok (r,t) ->
  U (poolIndex (locals s 0)) + U (locals s 1) < 1099511627776.
Proof.
  revert s. induction k as [|k IH]; intros s Res Small More Run;[discriminate|].
  change (step P (exec P k) litHashLoop s=Ok (r,t)) in Run.
  unfold litHashLoop in Run. cbn [step evalC evalCmp evalE bind] in Run.
  rewrite (proj2 (Z.ltb_lt _ _) More) in Run. cbn [bind] in Run.
  destruct (step P (exec P k) litHashBody s) as [[signal mid]|err] eqn:Body;
    cbn [bind] in Run;[|discriminate].
  destruct (lit_hash_body P (exec P k) s signal mid Res More Body) as [Signal State].
  subst signal mid.
  destruct (Z.eq_dec (U (locals s 2) + 1) (U (locals s 1))) as [Final|Again].
  - unfold litHashBody in Body. cbn [step evalE evalBin bind] in Body.
    destruct (ld64 (heap s) (tierA 0 (locals s 4)) (add (locals s 5) (locals s 2)))
      as [v|err] eqn:Read;[|discriminate Body].
    pose proof (@ld64_bound _ _ _ _ Read) as Hit.
    pose proof (pool_small_selected _ (locals s 4) Small) as Size.
    destruct Res as [_ [Index Bound]].
    rewrite Index,add_unsigned,Z.mod_small in Hit;[lia|].
    pose proof (U_range (poolIndex (locals s 0))). pose proof (U_range (locals s 2)).
    unfold wordModulus. lia.
  - refine (IH (hashAdvance s) (hash_advance_resolved _ Res) Small _ Run).
    change (U (add (locals s 2) (W 1)) < U (locals s 1)).
    rewrite add_unsigned,one_unsigned,Z.mod_small;[lia|].
    pose proof (U_range (locals s 2)). pose proof (U_range (locals s 1)). lia.
Qed.
Lemma checked k o n s vs t :
  PoolSmall (heap s) -> n <> W 0 ->
  invoke P (exec P k) "lit_hash" [o;n] s = Ok (vs,t) ->
  U (poolIndex o) + U n < 1099511627776.
Proof.
  intros Small Nonzero Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ codeHash Run) as (r & endstate & Body & _).
  destruct k as [|k]; [discriminate|].
  cbn [exec exactLitHash body step evalE bind] in Body.
  set (seed := setLoc (State (heap s) (localsInit [o;n])) 3 fnvSeed) in Body.
  destruct (step P (exec P k) (sliceResolve 0 1 4 5) seed)
    as [[signal mid]|err] eqn:Guard; cbn [bind] in Body; [|discriminate].
  destruct (slice_resolve_success P (exec P k) 0 1 4 5 seed signal mid
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Guard)
    as [RA [SA Bound]]. subst signal mid. cbn [bind] in Body.
  set (a:=sliceResolveState seed 0 4 5) in Body.
  assert (Resolved : HashResolved a) by (repeat split; try reflexivity; exact Bound).
  destruct (step P (exec P k) litHashLoop a) as [[flag after]|err] eqn:Loop;
    cbn [bind] in Body; [|discriminate].
  refine (last (Datatypes.S k) a flag after Resolved Small _ Loop).
  change (U (W 0) < U n). rewrite zero_unsigned.
  pose proof (U_range n). assert (U n <> 0).
  { intro Bad. apply Nonzero. apply U_injective. rewrite zero_unsigned. exact Bad. }
  lia.
Qed.
Local Opaque invoke.
Theorem strict k o n s vs t :
  PoolSmall (heap s) -> n <> W 0 ->
  invoke P (exec P k) "intern_ls" [o;n] s = Ok (vs,t) ->
  U (poolIndex o) + U n < 1099511627776.
Proof.
  intros Small Nonempty Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ internU Run) as (r & last & Body & _).
  destruct k as [|k]; [discriminate|].
  cbn [exec exactUniverseListIntern body universeListInternBody universeListInternHash
    step evalArgs evalE bind heap locals localsInit nth] in Body.
  match type of Body with
  | context [invoke ?p ?cont ?name ?args ?st] =>
    destruct (invoke p cont name args st) as [[answers mid]|err] eqn:Read;
      [exact (checked k o n st answers mid Small Nonempty Read)|discriminate Body]
  end.
Qed.
End AguaLPendingTempListPiLast.
Print Assumptions AguaLPendingTempListPiLast.strict.
