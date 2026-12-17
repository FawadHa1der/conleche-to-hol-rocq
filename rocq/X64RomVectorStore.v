(** Compose the two local writes, length check and array write. The
    +113 state witnesses the physical word as well as vectorStore. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinStart X64RomNamesHead X64InternEntrySteps X64NanonPushMemory
  X64RomNamesBytes X64RomNameBytes X64RomBlock X64RomParentSteps X64RomEqRun X64RomEqCaller
  X64RomVectorBytes X64RomVectorMemory X64RomVectorSteps X64CodeOverlay X64InternalImage
  X64AbiMemRelHidden X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaL AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame AguaCheckerTable.
Import X64Words X64 X64Memory X64CheckAPinStart X64RomNamesHead X64InternEntrySteps X64NanonPushMemory
  X64RomNamesBytes X64RomNameBytes X64RomBlock X64RomParentSteps X64RomEqRun X64RomEqCaller
  X64RomVectorBytes X64RomVectorMemory X64RomVectorSteps X64CodeOverlay X64InternalImage
  X64AbiMemRelHidden X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame.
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


(** The model of the write and the instruction trace differ in the scratch
    registers and flags only. Compare their memories before putting either
    memory beneath load, or the conversion checker may normalize the stores. *)
Local Lemma write_memory G x y :
  dmem x = dmem y -> dmem (vectorWrite G x) = dmem (vectorWrite G y).
Proof.
  intro Same. unfold vectorWrite, heapWrite. cbn [setMem dmem].
  rewrite Same. reflexivity.
Qed.

Local Lemma written_memory G t len :
  dmem (written G t len) = dmem (vectorWrite G t).
Proof.
  unfold written. apply write_memory. reflexivity.
Qed.

Local Lemma at_store_memory b G d len :
  dmem (machine (atStore b G d len)) = dmem (vectorWrite G (savedBoth d)).
Proof.
  unfold atStore. cbn [machine]. exact (written_memory G (savedBoth d) len).
Qed.

Local Lemma saved_change b t u :
  dmem u = dmem t -> regs u RSP = regs t RSP ->
  SavedSlots b t -> SavedSlots b u.
Proof.
  intros Memory SP [Cursor Count Index Handle Ret].
  constructor; unfold NameSlot; rewrite Memory, SP.
  - exact Cursor.
  - exact Count.
  - exact Index.
  - exact Handle.
  - exact Ret.
Qed.

Local Lemma stored_fields b G m d t s :
  FrameBounds G d 5 -> U (regs d RSP) - Z.of_nat (stackLow G) = 1073741664 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> VectorRoom m ->
  MemRel G (vectorHeap m) (dmem t) -> LoadedImage (checkerImage b) (dmem t) ->
  load 8 (dmem t) (cell G 128 1) = Some (U (W 67108864)) -> SavedSlots b t ->
  pc s = romNamesOffset b 113 -> dmem (machine s) = dmem t ->
  regs (machine s) RSP = regs t RSP -> regs (machine s) RSP = regs d RSP ->
  regs (machine s) R15 = regs d R15 -> regs (machine s) R14 = regs d R14 ->
  Stored b G m d s.
Proof.
  intros Bounds Space Table Room M Image Read Slots PC Memory Top SP Base Fuel.
  constructor.
  - exact PC.
  - rewrite Memory. exact Read.
  - rewrite Memory. exact M.
  - rewrite Memory. exact Image.
  - exact (saved_change b t (machine s) Memory Top Slots).
  - unfold FrameBounds, frameTop. rewrite SP. exact Bounds.
  - rewrite SP. exact Space.
  - rewrite Base. exact Table.
  - exact Fuel.
  - exact (proj2 (proj2 Room)).
Qed.

Local Lemma at_store_regs b G d len r :
  r <> RAX -> r <> RCX -> r <> RDX ->
  regs (machine (atStore b G d len)) r = regs d r.
Proof.
  intros A C D. unfold atStore, written, vectorAddress, checkedIndex, loadedIndex,
    vectorWrite, heapWrite, savedBoth, savedHandle, pinWrite.
  cbn [machine regs setMem setReg setFlags].
  rewrite !putReg_other by assumption. reflexivity.
Qed.

Local Lemma heap_sp G d : regs (vectorWrite G (savedBoth d)) RSP = regs d RSP.
Proof. reflexivity. Qed.

Lemma stored_result b G m d len :
  FrameBounds G d 5 -> U (regs d RSP) - Z.of_nat (stackLow G) = 1073741664 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> VectorRoom m ->
  let t := vectorWrite G (savedBoth d) in
  MemRel G (vectorHeap m) (dmem t) -> LoadedImage (checkerImage b) (dmem t) ->
  load 8 (dmem t) (cell G 128 1) = Some (U (W 67108864)) -> SavedSlots b t ->
  Stored b G m d (atStore b G d len).
Proof.
  intros Bounds Space Table Room t M Image Read Slots.
  refine (stored_fields b G m d t (atStore b G d len)
    Bounds Space Table Room M Image Read Slots _ _ _ _ _ _).
  - exact (stored_pc b).
  - exact (at_store_memory b G d len).
  - transitivity (regs d RSP).
    + apply at_store_regs; discriminate.
    + symmetry. exact (heap_sp G d).
  - apply at_store_regs; discriminate.
  - apply at_store_regs; discriminate.
  - apply at_store_regs; discriminate.
Qed.

(** Resolve the concrete stack displacement before using the local's
    memory for subsequent instruction reads. *)
Local Lemma local_write b G m d i off v :
  off = (8*i)%nat ->
  LayoutOk G -> LayoutApart (checkerImage b) G -> FrameBounds G d 5 ->
  MemRel G m (dmem d) -> LoadedImage (checkerImage b) (dmem d) -> (i < 5)%nat ->
  let t := pinWrite d off v in
  OwnedAt d i /\ MemRel G m (dmem t) /\ LoadedImage (checkerImage b) (dmem t).
Proof. intro E. subst off. exact (vector_local b G m d i v). Qed.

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
  destruct (local_write b G m d 3 24 (W 67108864) eq_refl Layout Apart Bounds M Loaded ltac:(lia))
    as [Own3 [M1 L1]].
  destruct (local_write b G m (savedHandle d) 0 0 (W 12) eq_refl Layout Apart Bounds M1 L1 ltac:(lia))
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
