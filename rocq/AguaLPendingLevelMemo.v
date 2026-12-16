(** The checker-level memo query is an instance of the stamped two-key
    finder. A successful guard either reads a live, positive matching
    entry or actually compares the two levels and updates the cache. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLFrontIdGet AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
  AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaLPendingValueCalls
  AguaCheckerSourceProgram AguaCheckerSourcePart029 AguaCheckerSourcePart031
  AguaCheckerSourcePart040.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLFrontIdGet AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
  AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaLPendingValueCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLevelMemo.

Definition schema := MemoSchema 105 (W 116).
Definition pinned m := readWord m (tier0 128) (W 53).

Lemma pin_code : lookup AguaCheckerSourceProgram "pin_word" = Some AguaCheckerSourceFn1297.
Proof. reflexivity. Qed.
Lemma find_code : lookup AguaCheckerSourceProgram "lq_find" = Some (exactMemoFind schema).
Proof.
  change (lookup AguaCheckerSourceProgram "lq_find" = Some AguaCheckerSourceFn0953).
  reflexivity.
Qed.
Lemma memo_code : lookup AguaCheckerSourceProgram "lvl_eq_c" = Some AguaCheckerSourceFn0999.
Proof. reflexivity. Qed.
Lemma rec_code : lookup AguaCheckerSourceProgram "lvl_eq_rec" = Some AguaCheckerSourceFn1001.
Proof. reflexivity. Qed.

Lemma one_ne_two : add (W 0) (W 1) <> W 2.
Proof.
  intro E. apply (f_equal U) in E. rewrite add_unsigned, !U_W in E. discriminate.
Qed.
Lemma zero_ne_two : W 0 <> W 2.
Proof. intro E. apply (f_equal U) in E. rewrite !U_W in E. discriminate. Qed.

Local Opaque AguaCheckerSourceProgram W U add mul sub ld64 invoke run X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap negb] in H.

Lemma pin fuel m values next :
  run AguaCheckerSourceProgram fuel "pin_word" [W 53] m = Ok (values,next) ->
  next = m /\ values = [pinned m] /\ readWord m (tier0 128) (W 0) <> W 0.
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pin_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn1297] in Body. reduce_body Body.
  destruct (ld64 m (tier0 128) (W 0)) as [flag|err] eqn:Flag; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb flag (W 0)) eqn:On; reduce_body Body; [discriminate|].
  destruct (ld64 m (tier0 128) (W 53)) as [z|err] eqn:Zero; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last values.
  change (State next (localsInit []) = State m (localsInit [])) in Final.
  injection Final as Same. split; [exact Same|].
  unfold pinned. rewrite (front_id_ld64 _ _ _ _ Flag), (front_id_ld64 _ _ _ _ Zero).
  exact (conj eq_refl (proj1 (X64Words.eqb_false _ _) On)).
Qed.

Lemma find fuel x z m values next :
  run AguaCheckerSourceProgram fuel "lq_find" [x;z] m = Ok (values,next) ->
  next = m /\ values = memoFindModel schema m x z /\
  exists slot steps, values = [W 0;slot;steps] \/ values = [W 1;slot;steps].
Proof.
  intro Call.
  destruct (memo_find_invoke AguaCheckerSourceProgram "lq_find" schema fuel
    (State m (localsInit [])) x z values (State next (localsInit []))
    find_code (from_run _ _ _ _ _ _ Call)) as (Model & Same & Nonempty).
  injection Same as After. split; [exact After|]. split; [exact Model|].
  change (values = memoFindModel schema m x z) in Model.
  rewrite Model in Nonempty |- *. unfold memoFindModel.
  destruct (memo_probe_outcome (words m (tier0 (memoArray schema))) x z (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome x z (memoCount schema m)) (W 0))
    as [Empty|Slots].
  - contradiction (Nonempty Empty).
  - exact Slots.
Qed.

Definition Positive m x z slot :=
  memoSlotStamp schema m slot = memoStamp schema m /\
  memoKey1 schema m slot = x /\ memoKey2 schema m slot = z /\
  memoValue schema m slot <> W 0.

Lemma hit m x z slot steps :
  memoFindModel schema m x z = [W 1;slot;steps] ->
  memoValue schema m slot <> W 0 -> Positive m x z slot.
Proof.
  intros Hit Cell.
  assert (Size : 0 < U (memoCount schema m)).
  { pose proof (U_range (memoCount schema m)).
    destruct (Z.eq_dec (U (memoCount schema m)) 0) as [Zero|Nonzero]; [|lia].
    unfold memoFindModel in Hit. rewrite memo_probe_full in Hit; [discriminate|].
    rewrite Zero. exact (proj1 (U_range _)). }
  unfold memoFindModel in Hit.
  destruct (memo_probe_hit (words m (tier0 (memoArray schema))) x z (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome x z (memoCount schema m)) (W 0) slot steps
    (memo_home_bounded x z (memoCount schema m) Size) Hit)
    as (j & Inside & Slot & Depth & Live & Key1 & Key2).
  subst slot. unfold memoProbeWord in Live. rewrite add_zero in Live.
  exact (conj Live (conj Key1 (conj Key2 Cell))).
Qed.

Definition Compared fuel x z m next :=
  exists n answers compared slots writes,
    fuel = Datatypes.S n /\
    run AguaCheckerSourceProgram n "lvl_eq" [x;z] m = Ok (answers,compared) /\
    head_word answers = W 2 /\
    run AguaCheckerSourceProgram n "lq_find" [x;z] compared = Ok (slots,compared) /\
    slots = memoFindModel schema compared x z /\
    run AguaCheckerSourceProgram n "lq_put"
      [x;z;sub (W 2) (W 1);head_word slots;head_word (tl slots)] compared = Ok (writes,next).

Lemma compare fuel x z m replies next :
  run AguaCheckerSourceProgram fuel "lvl_eq_rec" [x;z] m = Ok (replies,next) ->
  head_word replies = W 2 -> Compared fuel x z m next.
Proof.
  intros Call Answer.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rec_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn1001] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "lvl_eq" [x;z] m) as [[answers compared]|err]
    eqn:Eq; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) answers) (W 0)); reduce_body Body.
  { injection Body as Signal Last. subst sig replies. contradiction (zero_ne_two Answer). }
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "lq_find" [x;z] compared) as [[slots found]|err]
    eqn:Find; reduce_body Body; [|discriminate].
  destruct (find _ _ _ _ _ _ Find) as (Same & Model & _). subst found.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "lq_put"
    [x;z;sub (hd (W 0) answers) (W 1);hd (W 0) slots;hd (W 0) (tl slots)] compared)
    as [[writes after]|err] eqn:Put; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State after (localsInit [])) in Final.
  injection Final as Same. subst next.
  change (hd (W 0) answers = W 2) in Answer. rewrite Answer in Put.
  exists k,answers,compared,slots,writes.
  exact (conj eq_refl (conj Eq (conj Answer (conj Find (conj Model Put))))).
Qed.

Definition Trace fuel x z m next :=
  exists k slot steps,
    fuel = Datatypes.S k /\
    ((memoFindModel schema m x z = [W 1;slot;steps] /\ Positive m x z slot /\ next = m) \/
     (memoFindModel schema m x z = [W 0;slot;steps] /\ Compared k x z m next)).

Theorem answer fuel x z m replies next :
  run AguaCheckerSourceProgram fuel "lvl_eq_c" [x;z] m = Ok (replies,next) ->
  head_word replies = W 2 -> Trace fuel x z m next.
Proof.
  intros Call Answer.
  destruct (@invoke_body _ _ _ _ _ _ _ _ memo_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0999] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "lq_find" [x;z] m) as [[slots found]|err]
    eqn:Find; reduce_body Body; [|discriminate].
  destruct (find _ _ _ _ _ _ Find) as (Same & Model & slot & steps & Cases). subst found.
  exists k,slot,steps. split; [reflexivity|].
  destruct (X64Words.eqb (hd (W 0) slots) (W 0)) eqn:Test; reduce_body Body.
  - right. apply X64Words.eqb_spec in Test.
    split.
    { rewrite <- Model. destruct Cases as [Miss|Hit]; [exact Miss|].
      rewrite Hit in Test. exfalso.
      apply (f_equal U) in Test. cbn [hd] in Test. rewrite !U_W in Test. discriminate. }
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "lvl_eq_rec" [x;z] m) as [[answers after]|err]
      eqn:Rec; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst sig last replies.
    change (State next (localsInit []) = State after (localsInit [])) in Final.
    injection Final as Same. subst next.
    exact (compare _ _ _ _ _ _ Rec Answer).
  - left.
    assert (Hit : slots = [W 1;slot;steps]).
    { destruct Cases as [Miss|Hit]; [|exact Hit].
      rewrite Miss in Test. cbn [hd] in Test. rewrite X64Words.eqb_refl in Test. discriminate. }
    rewrite Hit in Body. reduce_body Body.
    destruct (ld64 m (tier0 105) (add (mul slot (W 4)) (W 3))) as [cell|err]
      eqn:Load; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst sig last replies.
    change (State next (localsInit []) = State m (localsInit [])) in Final.
    injection Final as Same.
    assert (Probe : memoFindModel schema m x z = [W 1;slot;steps]).
    { rewrite <- Model. exact Hit. }
    split; [exact Probe|]. split; [|exact Same].
    apply (hit _ _ _ _ _ Probe).
    change (readWord m (tier0 105) (add (mul slot (W 4)) (W 3)) <> W 0).
    rewrite (front_id_ld64 _ _ _ _ Load).
    change (add (if negb (X64Words.eqb cell (W 0)) then W 1 else W 0) (W 1) = W 2)
      in Answer.
    destruct (X64Words.eqb cell (W 0)) eqn:Zero.
    + contradiction (one_ne_two Answer).
    + exact (proj1 (X64Words.eqb_false _ _) Zero).
Qed.
End AguaLPendingLevelMemo.
Print Assumptions AguaLPendingLevelMemo.pin.
Print Assumptions AguaLPendingLevelMemo.answer.
