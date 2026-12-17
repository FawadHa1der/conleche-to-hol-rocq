(** Compose the two local writes, length check and array write. The
    +113 state witnesses the physical word as well as vectorStore. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64InternEntrySteps X64NanonPushMemory
  X64RomNamesBytes X64RomNameBytes X64RomBlock X64RomParentSteps X64RomEqRun X64RomEqCaller
  X64RomVectorBytes X64RomVectorMemory X64RomVectorSteps X64CodeOverlay X64InternalImage
  X64AbiMemRelHidden X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaL AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaCheckerTable.
Import X64Words X64 X64Memory X64InternEntrySteps X64NanonPushMemory
  X64RomNamesBytes X64RomNameBytes X64RomBlock X64RomParentSteps X64RomEqRun X64RomEqCaller
  X64RomVectorBytes X64RomVectorMemory X64RomVectorSteps X64CodeOverlay X64InternalImage
  X64AbiMemRelHidden X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomVectorStore.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume checkerTable vectorHeap.

Record Stored b G m d s : Prop := {
  st_pc : pc s = romNamesOffset b 113;
  st_word : load 8 (dmem (machine s)) (cell G 128 1) = Some (U (W 67108864));
  st_heap : MemRel G (vectorHeap m) (dmem (machine s));
  st_image : LoadedImage (checkerImage b) (dmem (machine s));
  st_slots : SavedSlots b (machine s);
  st_bounds : FrameBounds G (machine s) 5;
  st_space : U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741664;
  st_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  st_fuel : regs (machine s) R14 = regs d R14;
  st_bound : AguaL.bound (W 1) (AguaL.words m (AguaL.tier0 128)) = true
}.

Definition atStore b G d len :=
  State (written G (savedBoth d) len) (romNameOffset b 1066).

Lemma stored_result b G m d len :
  FrameBounds G d 5 -> U (regs d RSP) - Z.of_nat (stackLow G) = 1073741664 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> VectorRoom m ->
  let t := vectorWrite G (savedBoth d) in
  MemRel G (vectorHeap m) (dmem t) -> LoadedImage (checkerImage b) (dmem t) ->
  load 8 (dmem t) (cell G 128 1) = Some (U (W 67108864)) -> SavedSlots b t ->
  Stored b G m d (atStore b G d len).
Proof.
  intros Bounds Space Table Room t M Image Read Slots.
  constructor.
  - exact (stored_pc b).
  - exact Read.
  - exact M.
  - exact Image.
  - destruct Slots as [Cursor Count Index Handle Ret].
    constructor; [exact Cursor|exact Count|exact Index|exact Handle|exact Ret].
  - exact Bounds.
  - exact Space.
  - exact Table.
  - reflexivity.
  - exact (proj2 (proj2 Room)).
Qed.

Theorem first_store b G m v out :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus -> VectorRoom m ->
  RomEqResult b G m v out -> ReturnedSlots b G (machine out) ->
  forall bits, exists s rest,
    drive numericExecute 8 out bits = Some (s,rest) /\ Stored b G m (machine out) s.
Proof.
  intros Layout Table Apart Low High Room Eq Slots bits.
  pose (d := machine out).
  pose proof (eq_loaded _ _ _ _ _ Eq) as Loaded.
  pose proof (eq_mem _ _ _ _ _ Eq) as M.
  pose proof (eq_table _ _ _ _ _ Eq) as Base.
  pose proof (rs_bounds _ _ _ Slots) as Bounds.
  destruct (vector_local b G m d 3 (W 67108864) Layout Apart Bounds M Loaded ltac:(lia))
    as [Own3 [M1 L1]].
  destruct (vector_local b G m (savedHandle d) 0 (W 12) Layout Apart Bounds M1 L1 ltac:(lia))
    as [Own0 [M2 L2]].
  pose proof (saved_slots b G d Slots) as Saved.
  destruct (vector_write b G m (savedBoth d) Layout Table Apart Bounds M2 L2 Room Saved)
    as [Own [M3 [L3 [Value Kept]]]].
  pose proof (reserved_length G m (savedBoth d) Table M2 Base) as ReadLen.
  pose proof (vector_base G m (savedBoth d) Table M2 Base) as ReadBase.
  pose (finish := atStore b G d (vectorLen m)).
  pose (Q := fun s => s = finish).
  assert (Run : resume 8 Q out).
  { refine (resume_at_pc 8 Q out _ (eq_pc _ _ _ _ _ Eq) _).
    refine (save_steps b d 6 Q (vector_image b _ Low High Loaded)
      (eq_handle _ _ _ _ _ Eq) (eq_cursor _ _ _ _ _ Eq) Own3
      (vector_image b _ Low High L1) Own0 _).
    refine (access_steps b G (savedBoth d) (vectorLen m) 0 Q
      (vector_image b _ Low High L2) Saved ReadLen (proj1 Room) ReadBase Own _).
    exact (done Q finish eq_refl). }
  destruct (runs _ _ _ Run bits) as [s [rest [Exec Same]]].
  change (s = finish) in Same. subst s.
  exists finish,rest. split; [exact Exec|].
  exact (stored_result b G m d (vectorLen m) Bounds (eq_space _ _ _ _ _ Eq)
    Base Room M3 L3 Value Kept).
Qed.

End X64RomVectorStore.
Print Assumptions X64RomVectorStore.first_store.
