(** The tail call burns one unit of physical fuel. Zero fuel after the
    compiled interner is possible under its current postcondition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckerCallBytes X64InternEntryBytes
  X64NanonPushMemory X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomParentSteps
  X64RomVectorBytes X64RomVectorMemory X64RomVectorSteps X64RomVectorStore
  X64CodeOverlay X64InternalImage X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLStatementPost.
Import X64Words X64 X64Memory X64CheckerCallBytes X64InternEntryBytes
  X64NanonPushMemory X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomParentSteps
  X64RomVectorBytes X64RomVectorMemory X64RomVectorSteps X64RomVectorStore
  X64CodeOverlay X64InternalImage X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomVectorTail.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume vectorHeap.

Record TailResult b G m d ticks z : Prop := {
  tr_heap : MemRel G (vectorHeap m) (dmem (machine z));
  tr_image : LoadedImage (checkerImage b) (dmem (machine z));
  tr_word : load 8 (dmem (machine z)) (cell G 128 1) = Some (U (W 67108864));
  tr_cursor : regs (machine z) RDI = W 12;
  tr_count : regs (machine z) R8 = W 50;
  tr_index : regs (machine z) R9 = W 2;
  tr_table : U (regs (machine z) R15) = Z.of_nat (tableAddress G);
  tr_burn : regs (machine z) R14 = sub (regs d R14) (W 1);
  tr_branch :
    ((ticks = 7%nat /\ U (regs d R14) = 0 /\ pc z = exhaustedPC b /\
      U (regs (machine z) RSP) - Z.of_nat (stackLow G) = 1073741664) \/
     (ticks = 9%nat /\ 0 < U (regs d R14) /\
      U (regs (machine z) R14) = U (regs d R14) - 1 /\
      U (regs (machine z) RSP) - Z.of_nat (stackLow G) = 1073741704 /\
      RomNamesEntry b G (vectorHeap m) (W 12) (W 50) (W 2) (afterRomNamesCall b) z))
}.

Lemma release_stack G d : LayoutOk G -> FrameBounds G d 5 ->
  U (regs (released d) RSP) = U (regs d RSP) + 40.
Proof.
  intros Layout Bounds. unfold released. rewrite names_release_sp.
  change (U (offset (regs d RSP) 40) = U (regs d RSP) + 40).
  unfold offset. rewrite U_W. apply Z.mod_small.
  pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
  unfold FrameBounds, frameTop in Bounds. lia.
Qed.

Lemma next_entry b G m d s :
  LayoutOk G -> 0 <= b -> 2633170 + b < wordModulus -> Stored b G m d s ->
  RomNamesEntry b G (vectorHeap m) (W 12) (W 50) (W 2) (afterRomNamesCall b)
    (State (released (machine s)) (romNamesPC b)).
Proof.
  intros Layout Low High Store.
  pose proof (st_bounds _ _ _ _ _ Store) as Bounds.
  pose proof (st_space _ _ _ _ _ Store) as Space.
  pose proof (release_stack G (machine s) Layout Bounds) as SP.
  constructor; cbn [machine pc].
  - reflexivity.
  - exact (st_heap _ _ _ _ _ Store).
  - unfold FrameBounds, frameTop in Bounds |- *. rewrite SP. lia.
  - rewrite SP. lia.
  - exact (st_table _ _ _ _ _ Store).
  - unfold released. rewrite names_release_sp.
    exact (sv_return _ _ (st_slots _ _ _ _ _ Store)).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (original_image b _ (vector_image b _ Low High (st_image _ _ _ _ _ Store))).
Qed.

Lemma burned_out b G m d s :
  Stored b G m d s -> U (regs (machine s) R14) = 0 ->
  TailResult b G m d 7 (State (tested (machine s)) (exhaustedPC b)).
Proof.
  intros Store Zero.
  constructor; cbn [machine pc].
  - exact (st_heap _ _ _ _ _ Store).
  - exact (st_image _ _ _ _ _ Store).
  - exact (st_word _ _ _ _ _ Store).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (st_table _ _ _ _ _ Store).
  - rewrite <- (st_fuel _ _ _ _ _ Store). reflexivity.
  - left. rewrite <- (st_fuel _ _ _ _ _ Store).
    exact (conj eq_refl (conj Zero (conj eq_refl (st_space _ _ _ _ _ Store)))).
Qed.

Local Lemma release_fuel d :
  regs (namesRelease d) R14 = regs d R14.
Proof.
  unfold namesRelease. cbn [regs setReg setFlags].
  rewrite putReg_other by discriminate. reflexivity.
Qed.

Local Lemma args_fuel d : regs (nextArgs d) R14 = regs d R14.
Proof.
  unfold nextArgs, withIndex, countDown, withCount, newCursor.
  cbn [regs setReg setFlags]. repeat rewrite putReg_other by discriminate.
  reflexivity.
Qed.

Lemma entered b G m d s :
  LayoutOk G -> 0 <= b -> 2633170 + b < wordModulus -> Stored b G m d s ->
  0 < U (regs (machine s) R14) ->
  TailResult b G m d 9 (State (released (machine s)) (romNamesPC b)).
Proof.
  intros Layout Low High Store Pos.
  constructor; cbn [machine pc].
  - exact (st_heap _ _ _ _ _ Store).
  - exact (st_image _ _ _ _ _ Store).
  - exact (st_word _ _ _ _ _ Store).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (st_table _ _ _ _ _ Store).
  - rewrite <- (st_fuel _ _ _ _ _ Store). reflexivity.
  - right. rewrite <- (st_fuel _ _ _ _ _ Store).
    split; [reflexivity|]. split; [exact Pos|]. split.
    + unfold released. rewrite release_fuel. unfold tested.
      rewrite burned_positive_value; rewrite args_fuel; [reflexivity|exact Pos].
    + split.
      * rewrite (release_stack G _ Layout (st_bounds _ _ _ _ _ Store)).
        pose proof (st_space _ _ _ _ _ Store). lia.
      * exact (next_entry b G m d s Layout Low High Store).
Qed.

Theorem next_or_exhausted b G m d s :
  LayoutOk G -> 0 <= b -> 2633170 + b < wordModulus -> Stored b G m d s ->
  forall bits, exists ticks z rest, drive numericExecute ticks s bits = Some (z,rest) /\
    TailResult b G m d ticks z.
Proof.
  intros Layout Low High Store bits.
  pose proof (vector_image b _ Low High (st_image _ _ _ _ _ Store)) as Image.
  pose proof (st_slots _ _ _ _ _ Store) as Slots.
  pose proof (st_pc _ _ _ _ _ Store) as PC.
  destruct (Z.eq_dec (U (regs (machine s) R14)) 0) as [Zero|Nonzero].
  - pose (Q := TailResult b G m d 7).
    assert (Run : resume 7 Q s).
    { refine (resume_at_pc 7 Q s _ PC _).
      exact (out_of_fuel b (machine s) 0 Q Image Slots Zero
        (done Q _ (burned_out b G m d s Store Zero))). }
    exists 7%nat. exact (runs _ _ _ Run bits).
  - assert (Pos : 0 < U (regs (machine s) R14)) by
      (pose proof (U_range (regs (machine s) R14)); lia).
    pose (Q := TailResult b G m d 9).
    assert (Run : resume 9 Q s).
    { refine (resume_at_pc 9 Q s _ PC _).
      exact (tail_jump b (machine s) 0 Q Image Slots Pos
        (done Q _ (entered b G m d s Layout Low High Store Pos))). }
    exists 9%nat. exact (runs _ _ _ Run bits).
Qed.

End X64RomVectorTail.
