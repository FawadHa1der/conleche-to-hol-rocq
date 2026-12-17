(** Execute the first statement following intern_all_pins, using the
    current code and heap. Keep the two outer words across both spills,
    without resetting the remaining physical fuel. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CheckAPinStart
  X64CheckerCallBytes X64CheckAPinBytes X64CodeOverlay X64InternalImage
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomParentSteps
  X64RomNamesHead X64RomPairFrame X64ReservedRows X64ReservedSlots X64ReservedTrace
  X64FrontCallBytes X64FrontCallFrame X64InstallCountBytes X64InstallCountRead
  X64InstallCountSteps AguaL AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Memory X64MemoryFrames X64CheckAPinStart
  X64CheckerCallBytes X64CheckAPinBytes X64CodeOverlay X64InternalImage
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64RomParentSteps
  X64RomNamesHead X64RomPairFrame X64ReservedRows X64ReservedSlots X64ReservedTrace
  X64FrontCallBytes X64FrontCallFrame X64InstallCountBytes X64InstallCountRead
  X64InstallCountSteps AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InstallCount.

Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume drive numericExecute.

Lemma slot_three_keeps d i v :
  (i <= 7)%nat -> i <> 3%nat -> NameSlot d i v -> NameSlot (slotSaved d 3) i v.
Proof.
  intros I Diff Read. unfold NameSlot, slotSaved in *. cbn [pinWrite setMem dmem regs].
  rewrite (@store_preserves_other_array_word (dmem d) (regs d RSP) 3 i (regs d RAX))
    by (unfold wordModulus; lia).
  exact Read.
Qed.

Record CountError b G m d s : Prop := {
  ce_pc : pc s = pinErrorPC b;
  ce_empty : U (countLen m) = 0;
  ce_source : countLoad m = AguaL.Error AguaL.OutOfBounds;
  ce_memory : MemRel G m (dmem (machine s));
  ce_image : LoadedImage (checkerImage b) (dmem (machine s));
  ce_branch : test CBE (status (machine s)) = true;
  ce_counter : regs (machine s) R14 = regs d R14;
  ce_post : SPost G 7 d (machine s)
}.

Record CountFound b G m d s : Prop := {
  cf_at : CallerAt b G (installArgsPC b) m s;
  cf_room : 0 < U (countLen m);
  cf_source : countLoad m = AguaL.Ok (regs (machine s) RAX);
  cf_branch : test CBE (status (machine s)) = false;
  cf_counter : regs (machine s) R14 = regs d R14;
  cf_post : SPost G 7 d (machine s);
  cf_result : NameSlot (machine s) 2 (regs d RAX);
  cf_count : NameSlot (machine s) 3 (regs (machine s) RAX);
  cf_kept : forall i v, (i <= 7)%nat -> i <> 2%nat -> i <> 3%nat ->
    NameSlot d i v -> NameSlot (machine s) i v
}.

Lemma count_error b G m d :
  CountMetadata G m (slotSaved d 2) -> U (countLen m) = 0 ->
  MemRel G m (dmem (slotSaved d 2)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 2)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d 2)) ->
  CountError b G m d (State (compared d m) (pinErrorPC b)).
Proof.
  intros Meta Empty Mem Image Keep. constructor.
  - reflexivity.
  - exact Empty.
  - exact (cm_empty _ _ _ Meta Empty).
  - exact Mem.
  - exact Image.
  - cbn [machine]. rewrite count_flag, Empty. reflexivity.
  - reflexivity.
  - constructor; [reflexivity|reflexivity|reflexivity|exact (Z.le_refl (U (regs d R14)))|].
    exact (@pres_mono G (frameTop d 5) (frameTop d 7) (dmem d) (dmem (slotSaved d 2))
        Keep ltac:(unfold frameTop; lia)).
Qed.

Lemma count_found b G m d :
  CountMetadata G m (slotSaved d 2) -> 0 < U (countLen m) ->
  Distance G d = 1073741760 -> U (regs d R15) = Z.of_nat (tableAddress G) ->
  U (regs d R14) <= 4611686018427366514 ->
  MemRel G m (dmem (captured G d m)) -> LoadedImage (checkerImage b) (dmem (captured G d m)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d 2)) ->
  Pres G (frameTop d 5) (dmem (slotSaved d 2)) (dmem (captured G d m)) ->
  CountFound b G m d (State (captured G d m) (installArgsPC b)).
Proof.
  intros Meta Pos Space Base Fuel Memory Image First Second.
  pose (t := sampled G d m).
  constructor.
  - constructor; [reflexivity|exact Memory|exact Image|exact Space|exact Base|exact Fuel].
  - exact Pos.
  - exact (proj1 (cm_full _ _ _ Meta Pos)).
  - change (test CBE (status (compared d m)) = false).
    rewrite count_flag. apply Z.leb_gt. exact Pos.
  - reflexivity.
  - constructor; [reflexivity|reflexivity|reflexivity|exact (Z.le_refl (U (regs d R14)))|].
    exact (@pres_mono G (frameTop d 5) (frameTop d 7) (dmem d) (dmem (captured G d m))
      (@pres_trans G (frameTop d 5) _ _ _ First Second) ltac:(unfold frameTop; lia)).
  - exact (slot_three_keeps t 2 (regs d RAX) ltac:(lia) ltac:(lia)
      (saved_slot d 2 t 2 _ eq_refl eq_refl (name_slot_store d 2 (regs d RAX)))).
  - exact (name_slot_store t 3 (regs t RAX)).
  - intros i v I NotTwo NotThree Read.
    exact (slot_three_keeps t i v I NotThree
      (saved_slot d 2 t i _ eq_refl eq_refl (other_local d i v I NotTwo Read))).
Qed.

Definition CountOutcome b G m d (ticks : nat) s :=
  (ticks = 3%nat /\ CountError b G m d s) \/
  (ticks = 6%nat /\ CountFound b G m d s).

Theorem load_count b G m u :
  Setup b G -> CallerAt b G (afterAllPins b) m u ->
  forall bits, exists ticks s last,
    drive numericExecute ticks u bits = Some (s,last) /\
    CountOutcome b G m (machine u) ticks s.
Proof.
  intros [Layout Size Table Apart Low High] [PC Mem Image Space Base Fuel] bits.
  pose (d := machine u).
  destruct (check_frame G d Size Space) as [_ [Bounds _]].
  destruct (spill_result b G m d 2 ltac:(lia) Layout Bounds Mem Apart Image)
    as [Own [Memory [Code First]]].
  pose proof (compare_slice b _ Low High Image) as Before.
  pose proof (compare_slice b _ Low High Code) as Compare.
  pose proof (count_slice b _ Low High Code) as Count.
  pose proof (count_metadata G m (slotSaved d 2) Layout Table Memory Base) as Meta.
  pose (P := CountOutcome b G m d).
  destruct (Z.eq_dec (U (countLen m)) 0) as [Empty|Nonzero].
  - pose (Q := P 3%nat).
    assert (Stop : Q (State (compared d m) (pinErrorPC b))).
    { left. split; [reflexivity|]. exact (count_error b G m d Meta Empty Memory Code First). }
    assert (Run : resume 3 Q u).
    { refine (resume_at_pc 3 Q u _ PC _).
      eapply (count_guard_steps b G d m 0 Q Before Own Compare Count Meta).
      unfold countNext. rewrite Empty. exact (done Q _ Stop). }
    exists 3%nat. exact (runs _ _ _ Run bits).
  - assert (Pos : 0 < U (countLen m)) by (pose proof (U_range (countLen m)); lia).
    destruct (spill_result b G m (sampled G d m) 3 ltac:(lia)
      Layout Bounds Memory Apart Code) as [Room [Updated [Loaded Second]]].
    pose (Q := P 6%nat).
    assert (Start : Q (State (captured G d m) (installArgsPC b))).
    { right. split; [reflexivity|].
      exact (count_found b G m d Meta Pos Space Base Fuel Updated Loaded First Second). }
    assert (Run : resume 6 Q u).
    { refine (resume_at_pc 6 Q u _ PC _).
      exact (count_success_steps b G d m 0 Q Before Own Compare Count Meta Pos Room
        (done Q _ Start)). }
    exists 6%nat. exact (runs _ _ _ Run bits).
Qed.

End X64InstallCount.
