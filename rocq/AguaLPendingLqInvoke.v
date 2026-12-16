(** Connect the two branches of the generated lq_put to the returned
    probe triple. Only successful, nonempty probes are eligible. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLEnvPromoteCv
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindFunction
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLArenaMemoPutHit
  AguaLArenaMemoValueWrite AguaLPendingValueCalls AguaLPendingLevelMemo
  AguaLPendingLqSlots AguaLPendingLqFresh AguaLPendingLqPut
  AguaCheckerSourceProgram AguaCheckerSourcePart029.
Import ListNotations X64Words AguaL AguaLStage AguaLEnvPromoteCv
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindFunction
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLArenaMemoPutHit
  AguaLArenaMemoValueWrite AguaLPendingValueCalls AguaLPendingLevelMemo
  AguaLPendingLqSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLqInvoke.

Lemma put_code : lookup AguaCheckerSourceProgram "lq_put" =
  Some (exactMemoPut schema (memoGrowBlock schema)).
Proof.
  change (lookup AguaCheckerSourceProgram "lq_put" = Some AguaCheckerSourceFn0954).
  reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram W U add mul invoke run.

Lemma outcome m x y :
  memoFindModel schema m x y <> [] ->
  exists slot steps,
    memoFindModel schema m x y = [W 0;slot;steps] \/
    memoFindModel schema m x y = [W 1;slot;steps].
Proof.
  unfold memoFindModel. intro Nonempty.
  destruct (memo_probe_outcome (words m (tier0 (memoArray schema))) x y (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome x y (memoCount schema m)) (W 0))
    as [Empty|Slots].
  - contradiction (Nonempty Empty).
  - exact Slots.
Qed.

Lemma miss_run fuel m names levels z x y value slot steps writes final :
  Valid m names levels z ->
  New names levels z x y value ->
  memoFindModel schema m x y = [W 0;slot;steps] ->
  run AguaCheckerSourceProgram fuel "lq_put" [x;y;value;W 0;slot] m = Ok (writes,final) ->
  Valid final names levels z.
Proof.
  intros Before Write Miss Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ put_code (from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Output).
  destruct fuel as [|k]; [discriminate|].
  rewrite exec_unroll in Body.
  change (State final (localsInit []) = State (heap last) (localsInit [])) in Output.
  injection Output as Same. rewrite Same.
  exact (AguaLPendingLqPut.fresh_body AguaCheckerSourceProgram k
    (State m (localsInit [x;y;value;W 0;slot])) r last names levels z steps
    Before Write eq_refl Miss Body).
Qed.

Lemma hit_run fuel m names levels z x y value slot steps writes final :
  Valid m names levels z ->
  New names levels z x y value ->
  memoFindModel schema m x y = [W 1;slot;steps] ->
  run AguaCheckerSourceProgram fuel "lq_put" [x;y;value;W 1;slot] m = Ok (writes,final) ->
  Valid final names levels z.
Proof.
  intros Before Write Hit Run.
  assert (Found : W 1 <> W 0).
  { intro Equal. apply (f_equal U) in Equal. rewrite !U_W in Equal. discriminate. }
  destruct (memo_put_hit_invoke AguaCheckerSourceProgram fuel "lq_put" schema
    (memoGrowBlock schema) (State m (localsInit [])) x y value (W 1) slot writes
    (State final (localsInit [])) put_code Found (from_run _ _ _ _ _ _ Run))
    as (_ & _ & Memory & _).
  change (final = memoSetValue schema m slot value) in Memory. rewrite Memory.
  exact (AguaLPendingLqFresh.hit m names levels z x y value slot steps Before Write Hit).
Qed.

Theorem put fuel m names levels z x y value slots writes final :
  Valid m names levels z ->
  New names levels z x y value ->
  slots = memoFindModel schema m x y ->
  slots <> [] ->
  run AguaCheckerSourceProgram fuel "lq_put"
    [x;y;value;head_word slots;head_word (tl slots)] m = Ok (writes,final) ->
  Valid final names levels z.
Proof.
  intros Before Write Model Nonempty Run. subst slots.
  destruct (outcome m x y Nonempty) as (slot & steps & [Miss|Hit]).
  - rewrite Miss in Run.
    exact (miss_run fuel m names levels z x y value slot steps writes final Before Write Miss Run).
  - rewrite Hit in Run.
    exact (hit_run fuel m names levels z x y value slot steps writes final Before Write Hit Run).
Qed.

Theorem find_put fuel m names levels z x y value slots writes final :
  Valid m names levels z ->
  New names levels z x y value ->
  run AguaCheckerSourceProgram fuel "lq_find" [x;y] m = Ok (slots,m) ->
  run AguaCheckerSourceProgram fuel "lq_put"
    [x;y;value;head_word slots;head_word (tl slots)] m = Ok (writes,final) ->
  Valid final names levels z.
Proof.
  intros Before Write Find Run.
  destruct (AguaLPendingLevelMemo.find _ _ _ _ _ _ Find)
    as (_ & Model & slot & steps & Cases).
  apply (put fuel m names levels z x y value slots writes final Before Write Model);
    [destruct Cases as [Miss|Hit]; [rewrite Miss|rewrite Hit]; discriminate|exact Run].
Qed.
End AguaLPendingLqInvoke.
Print Assumptions
  AguaLPendingLqInvoke.put_code
  AguaLPendingLqInvoke.put
  AguaLPendingLqInvoke.find_put.
