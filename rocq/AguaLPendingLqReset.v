(** Scratch_drop invalidates the level-equality table. Scratch_enter
    preserves it. Recover the real clear, including its overflow guard,
    from the old header and slot stamp bounds alone. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaLArenaMemoFindFunction AguaLArenaMemoLogicalHit
  AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke AguaLArenaMemoClearFrame
  AguaLArenaMemoClearArithmetic AguaLArenaProtectedMemos
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame
  AguaLArenaScratchResetInvoke AguaLArenaScratchResetNameFrame
  AguaLIwReset AguaLIwResetGraph AguaLPendingLevelMemo
  AguaCheckerSourceProgram AguaCheckerSourcePart016 AguaCheckerSourcePart029
  AguaCheckerSourcePart046.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaLArenaMemoFindFunction AguaLArenaMemoLogicalHit
  AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke AguaLArenaMemoClearFrame
  AguaLArenaMemoClearArithmetic AguaLArenaProtectedMemos
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame
  AguaLArenaScratchResetInvoke AguaLArenaScratchResetNameFrame
  AguaLIwReset AguaLPendingLevelMemo.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLqReset.

Definition Bounded m :=
  U (readWord m (tier0 105) (W 0)) <= U (memoStamp schema m) /\
  forall j, U j < memoSlots schema m ->
    U (memoSlotStamp schema m j) <= U (memoStamp schema m).

Definition Cold m :=
  U (memoControl schema) + 2 <= Z.of_nat (List.length (words m (tier0 1))) /\
  U (readWord m (tier0 105) (W 0)) < U (memoStamp schema m) /\
  forall j, U j < memoSlots schema m ->
    U (memoSlotStamp schema m j) < U (memoStamp schema m).

Definition Stable := MemoFrame schema.
Lemma compose m t u : Stable m t -> Stable t u -> Stable m u.
Proof.
  intros [A [B C]] [D [E F]].
  exact (conj (eq_trans D A) (conj (eq_trans E B) (eq_trans F C))).
Qed.
Lemma unchanged m : Stable m m.
Proof. split; [reflexivity|split;reflexivity]. Qed.
Lemma region_bounded m : MemoRegionOK schema m -> Bounded m.
Proof. intros [_ [Slots [_ Header]]]. exact (conj Header Slots). Qed.
Lemma bounded_frame m t : Stable m t -> Bounded m -> Bounded t.
Proof.
  intros F [Header Slots].
  destruct (memo_frame_header schema m t F) as [Same [_ [_ Count]]].
  unfold Bounded. rewrite Same, Count. split.
  - change (U (readWord t (tier0 (memoArray schema)) (W 0)) <= U (memoStamp schema m)).
    unfold readWord. rewrite (proj1 F). exact Header.
  - intros j InBounds. rewrite (proj1 (memo_frame_entries _ _ _ F j)).
    exact (Slots _ InBounds).
Qed.
Lemma cold_frame m t : Stable m t -> Cold m -> Cold t.
Proof.
  intros F [Room [Header Slots]].
  destruct (memo_frame_header schema m t F) as [Same [_ [_ Count]]].
  unfold Cold. rewrite Same, Count, (proj2 (proj2 F)). split; [exact Room|]. split.
  - change (U (readWord t (tier0 (memoArray schema)) (W 0)) < U (memoStamp schema m)).
    unfold readWord. rewrite (proj1 F). exact Header.
  - intros j InBounds. rewrite (proj1 (memo_frame_entries _ _ _ F j)).
    exact (Slots _ InBounds).
Qed.

Lemma cold_region m : Cold m ->
  memoStamp schema m <> W 0 /\ MemoRegionOK schema m /\
  forall j, InRegion (memoBase schema m) (memoCount schema m) j ->
    memoSlotStamp schema m j <> memoStamp schema m.
Proof.
  intros [_ [Header Slots]].
  assert (Old : X64Words.eqb (readWord m (tier0 (memoArray schema)) (W 0))
                  (memoStamp schema m) = false).
  { apply X64Words.eqb_false. intro Same. change (readWord m (tier0 105) (W 0) = memoStamp schema m) in Same.
    rewrite Same in Header. lia. }
  assert (Region : U (memoCount schema m) = 0 \/
           1 <= U (memoBase schema m) /\
           U (memoBase schema m) + U (memoCount schema m) <= memoSlots schema m).
  { unfold memoBase,memoCount,memoSlots. rewrite Old,one_unsigned.
    destruct (default_count_bounds (len64 m (tier0 (memoArray schema))))
      as [Zero|[Room _]]; [left;exact Zero|right;split;lia]. }
  assert (Stale : forall j, U j < memoSlots schema m -> memoSlotStamp schema m j <> memoStamp schema m).
  { intros j Inside Same. pose proof (Slots _ Inside) as Earlier. rewrite Same in Earlier. lia. }
  split.
  - intro Zero. rewrite Zero,zero_unsigned in Header.
    pose proof (U_range (readWord m (tier0 105) (W 0))). lia.
  - split.
    + unfold MemoRegionOK. split; [exact Region|]. split.
      * intros j Bound. exact (Z.lt_le_incl _ _ (Slots j Bound)).
      * split; [intros j _ Inside;exact (Stale _ Inside)|exact (Z.lt_le_incl _ _ Header)].
    + intros j [Low High]. apply Stale. destruct Region as [Zero|[_ End]]; lia.
Qed.

Theorem empty K V codec VR m : Cold m ->
  MemoRelation K V schema codec VR m (fun _ => None).
Proof.
  intro C. destruct (cold_region m C) as (Stamp & Region & Stale).
  split; [exact (proj1 C)|]. split; [exact Stamp|]. split; [exact Region|].
  unfold MemoAt. split.
  - intros j Inside Live. contradiction (Stale j Inside Live).
  - split; [intros j j' Inside _ Live;contradiction (Stale j Inside Live)|discriminate].
Qed.

(** Even a caller presenting the tombstone word cannot observe a stale
    positive entry. The first probe is a miss or the table has no slots. *)
Theorem first_probe m x z : Cold m ->
  memoFindModel schema m x z = [] \/
  exists slot, memoFindModel schema m x z = [W 0;slot;W 0].
Proof.
  intro C. destruct (cold_region m C) as (_ & Region & Stale).
  unfold memoFindModel. rewrite memo_probe_equation.
  destruct (U (W 0) <? U (memoCount schema m)) eqn:Positive; [|left;reflexivity].
  apply Z.ltb_lt in Positive. rewrite zero_unsigned in Positive.
  set (cursor := memoHome x z (memoCount schema m)).
  pose proof (memo_home_bounded x z _ Positive) as Bound.
  pose proof (Stale _ (AguaLArenaMemoLogicalHit.memo_region_offset schema m cursor Region Bound)) as Dead.
  assert (Mismatch : X64Words.eqb
    (memoProbeWord (words m (tier0 (memoArray schema))) (memoBase schema m) cursor (W 0))
    (memoStamp schema m) = false).
  { apply X64Words.eqb_false. unfold memoProbeWord. rewrite add_zero. exact Dead. }
  rewrite Mismatch. right. eexists. reflexivity.
Qed.

Lemma clear_code : lookup AguaCheckerSourceProgram "lq_clear" = Some (exactMemoClear schema).
Proof.
  change (lookup AguaCheckerSourceProgram "lq_clear" = Some AguaCheckerSourceFn0952).
  reflexivity.
Qed.
Lemma reset_code : lookup AguaCheckerSourceProgram "scratch_reset" = Some exactScratchReset.
Proof. change (lookup AguaCheckerSourceProgram "scratch_reset" = Some AguaCheckerSourceFn1503).
  reflexivity. Qed.

Definition clearsBefore : list (string * Z) :=
  [("wc_clear",96);("wk_clear",98);("wh_clear",100);("in_clear",102);
   ("io_clear",104);("de_clear",106);("ct_clear",108);("cv_clear",110);("rr_clear",112)].
Definition clearsAfter : list (string * Z) := [("lsq_clear",118)].
Definition clearsEnter : list (string * Z) :=
  [("bm_clear",24);("lf_clear",42);("if_clear",44);("fm_clear",46)].
Definition Other (p : string * Z) :=
  lookup AguaCheckerSourceProgram (fst p) = Some (exactMemoClear (MemoSchema 0 (W (snd p)))) /\
  W (snd p) <> W 116 /\ add (W (snd p)) (W 1) <> W 116.
Fixpoint clearing (xs : list (string * Z)) tail :=
  match xs with
  | [] => tail
  | (name,_)::rest => Seq (Call [0%nat] name []) (clearing rest tail)
  end.
Definition finish := Return [Const (W 0)].
Definition flushBody := clearing clearsBefore
  (Seq (Call [0%nat] "lq_clear" []) (clearing clearsAfter finish)).
Definition enterBody := Seq (Call [0%nat] "scratch_reset" [Const (W 1)])
  (clearing clearsEnter finish).
Definition dropBody := Seq (Call [0%nat] "flush_caches" [])
  (Seq (Call [0%nat] "scratch_reset" [Const (W 0)]) finish).

Lemma flush_code : lookup AguaCheckerSourceProgram "flush_caches" = Some (FunDecl 0 1 flushBody).
Proof. change (lookup AguaCheckerSourceProgram "flush_caches" = Some AguaCheckerSourceFn0520).
  reflexivity. Qed.
Lemma enter_code : lookup AguaCheckerSourceProgram "scratch_enter" = Some (FunDecl 0 1 enterBody).
Proof. change (lookup AguaCheckerSourceProgram "scratch_enter" = Some AguaCheckerSourceFn1502).
  reflexivity. Qed.
Lemma drop_code : lookup AguaCheckerSourceProgram "scratch_drop" = Some (FunDecl 0 1 dropBody).
Proof. change (lookup AguaCheckerSourceProgram "scratch_drop" = Some AguaCheckerSourceFn1501).
  reflexivity. Qed.
Local Ltac other_calls :=
  repeat (apply Forall_cons; [unfold Other; split; [reflexivity|split; vm_compute; discriminate]|]);
  apply Forall_nil.
Lemma before_safe : Forall Other clearsBefore.
Proof. unfold clearsBefore. other_calls. Qed.
Lemma after_safe : Forall Other clearsAfter.
Proof. unfold clearsAfter. other_calls. Qed.
Lemma enter_safe : Forall Other clearsEnter.
Proof. unfold clearsEnter. other_calls. Qed.

Lemma lq_control : U (memoControl schema) = 116.
Proof. reflexivity. Qed.
Lemma lq_live : U (add (memoControl schema) (W 1)) = 117.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke W U add mul set64 memoClearMemory scratchResetMemory.
(** A zero old stamp is harmless when the old cells are bounded by it.
    The successful guard alone excludes wrap of the next stamp. *)
Lemma next_stamp old :
  X64Words.eqb (add old (W 2)) (W 0) = false ->
  U (add (add old (W 1)) (W 1)) = U (add old (W 1)) + 1.
Proof.
  intro Guard.
  destruct (X64Words.eqb (add old (W 1)) (W 0)) eqn:Nonzero.
  - apply X64Words.eqb_spec in Nonzero. rewrite Nonzero,zero_add_one,zero_unsigned,one_unsigned.
    reflexivity.
  - destruct (memo_clear_epoch old (proj1 (X64Words.eqb_false _ _) Nonzero)
      (proj1 (X64Words.eqb_false _ _) Guard)) as (_ & Old & New & _).
    rewrite New,Old. lia.
Qed.
Lemma clear_cold k s ws t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "lq_clear" [] s = Ok (ws,t) -> Bounded (heap s) -> Cold (heap t).
Proof.
  intros Run [Header Slots].
  destruct (memo_clear_invoke AguaCheckerSourceProgram "lq_clear" schema
    k s ws t clear_code Run) as (_ & Final & Guard & Bound & Next).
  subst t. cbn [heap setHeap].
  assert (Growth : U (memoStamp schema (memoClearMemory schema (heap s))) =
      U (memoStamp schema (heap s)) + 1).
  { rewrite memo_clear_stamp by exact Bound. unfold memoStamp. exact (next_stamp _ Guard). }
  split.
  - rewrite memo_clear_size. unfold bound in Next. apply Z.ltb_lt in Next.
    rewrite lq_live in Next. rewrite lq_control. lia.
  - split.
    + assert (Kept : readWord (memoClearMemory schema (heap s)) (tier0 105) (W 0) =
           readWord (heap s) (tier0 105) (W 0)).
      { unfold readWord. rewrite memo_clear_arrays by discriminate. reflexivity. }
      rewrite Growth,Kept. lia.
    + intros j InBounds. rewrite memo_clear_slots in InBounds by discriminate.
      rewrite memo_clear_slot_stamp by discriminate. rewrite Growth.
      pose proof (Slots _ InBounds). lia.
Qed.

Lemma scratch_frame m f : Stable m (scratchResetMemory m f).
Proof.
  destruct (scratch_reset_frame m f) as (Size & _ & _ & Arrays).
  split.
  - apply Arrays; [discriminate|discriminate|].
    intros sa Inside Same. apply (f_equal arr) in Same.
    change (105%nat = sa) in Same. subst sa.
    cbn [scratchSlots In] in Inside. intuition discriminate.
  - split; [|apply Size].
    apply scratch_reset_other_control; [vm_compute;discriminate|vm_compute;discriminate|
      vm_compute;discriminate|apply scratch_counts_apart;vm_compute;reflexivity].
Qed.

Lemma iw_frame m : Stable m (iwResetMemory m).
Proof.
  split; [apply AguaLIwResetGraph.arrays;discriminate|]. split.
  - apply AguaLIwResetGraph.controls. vm_compute. discriminate.
  - unfold iwResetMemory. apply size_set64.
Qed.

Lemma clear_other k name index s ws t :
  Other (name,index) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name [] s = Ok (ws,t) -> Stable (heap s) (heap t).
Proof.
  intros [Lookup [First Second]] Call.
  destruct (memo_clear_invoke AguaCheckerSourceProgram name (MemoSchema 0 (W index))
    k s ws t Lookup Call) as (_ & Last & _).
  subst t. cbn [heap setHeap]. split.
  - apply memo_clear_arrays. discriminate.
  - split; [apply memo_clear_other_control; [exact First|exact Second]|apply memo_clear_size].
Qed.

(** Peel a block of other successful clear calls without expanding
    their store terms into the remaining program. *)
Lemma prefix k xs tail s sig t :
  Forall Other xs ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (clearing xs tail) s = Ok (sig,t) ->
  exists u, Stable (heap s) (heap u) /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) tail u = Ok (sig,t).
Proof.
  intro Safe. revert s. induction Safe as [|[name index] rest Head Tail IH]; intros s Run.
  - exists s. exact (conj (unchanged _) Run).
  - change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) (Seq (Call [0%nat] name []) (clearing rest tail)) s = Ok (sig,t)) in Run.
    cbn [step evalArgs bind] in Run.
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) name [] s)
      as [[ws middle]|err] eqn:Call; cbn [bind] in Run; [|discriminate].
    destruct (IH (setLocs middle [0%nat] ws) Run) as (u & F & Done).
    exists u. exact (conj (compose _ (heap middle) _ (clear_other _ _ _ _ _ _ Head Call) F) Done).
Qed.

Lemma tail_frame k xs s sig t :
  Forall Other xs ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (clearing xs finish) s = Ok (sig,t) -> Stable (heap s) (heap t).
Proof.
  intros Safe Run. destruct (prefix _ _ _ _ _ _ Safe Run) as (u & F & End).
  cbn [finish step evalArgs evalE bind] in End. injection End as Signal Same.
  subst u. exact F.
Qed.

Definition Advance m t :=
  exists k before ws after,
    Stable m (heap before) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "lq_clear" [] before = Ok (ws,after) /\
    Stable (heap after) t.
Lemma advance_frame m t u : Advance m t -> Stable t u -> Advance m u.
Proof.
  intros (k & before & ws & after & F & Call & G) Last.
  exists k,before,ws,after. exact (conj F (conj Call (compose _ _ _ G Last))).
Qed.
Theorem advance_cold m t : Advance m t -> Bounded m -> Cold t.
Proof.
  intros (k & before & ws & after & F & Call & G) Bound.
  exact (cold_frame _ _ G (clear_cold _ _ _ _ Call (bounded_frame _ _ F Bound))).
Qed.

Theorem flush fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "flush_caches" [] s = Ok (values,t) -> Advance (heap s) (heap t).
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ flush_code Call)
    as (sig & last & Body & _ & Final).
  subst t. destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) flushBody
    (State (heap s) (localsInit [])) = Ok (sig,last)) in Body.
  unfold flushBody in Body.
  destruct (prefix _ _ _ _ _ _ before_safe Body) as (before & F & Tail).
  cbn [step evalArgs bind] in Tail.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "lq_clear" [] before) as [[ws after]|err] eqn:Clear; cbn [bind] in Tail; [|discriminate].
  exists k,before,ws,after. split; [exact F|]. split; [exact Clear|].
  exact (tail_frame k clearsAfter (setLocs after [0%nat] ws) sig last after_safe Tail).
Qed.

Lemma reset k s f values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_reset" [f] s = Ok (values,t) -> Stable (heap s) (heap t).
Proof.
  intro Call. destruct (scratch_reset_success _ _ _ _ _ _ reset_code Call) as (_ & Last & _).
  subst t. exact (scratch_frame _ f).
Qed.

Theorem enter fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_enter" [] s = Ok (values,t) -> Stable (heap s) (heap t).
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ enter_code Call)
    as (sig & last & Body & _ & Final).
  subst t. destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body enterBody step evalE evalArgs bind] in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_reset" [W 1] (State (heap s) (localsInit [])))
    as [[ws after]|err] eqn:Reset; cbn [bind] in Body; [|discriminate].
  exact (compose _ (heap after) _ (reset _ _ _ _ _ Reset)
    (tail_frame k clearsEnter (setLocs after [0%nat] ws) sig last enter_safe Body)).
Qed.

Theorem drop fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_drop" [] s = Ok (values,t) -> Advance (heap s) (heap t).
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ drop_code Call)
    as (sig & last & Body & _ & Final).
  subst t. destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body dropBody step evalE evalArgs bind] in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "flush_caches" [] (State (heap s) (localsInit [])))
    as [[ws after]|err] eqn:Flush; cbn [step evalE evalArgs bind] in Body; [|discriminate].
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_reset" [W 0] (setLocs after [0%nat] ws))
    as [[rs completed]|err] eqn:Reset;
    cbn [finish step evalE evalArgs bind] in Body; [|discriminate].
  injection Body as Signal Same. subst last.
  exact (advance_frame _ (heap after) _ (flush _ _ _ _ Flush) (reset _ _ _ _ _ Reset)).
Qed.

End AguaLPendingLqReset.
Print Assumptions AguaLPendingLqReset.drop AguaLPendingLqReset.enter
  AguaLPendingLqReset.advance_cold AguaLPendingLqReset.empty AguaLPendingLqReset.first_probe.
