(** Preserve the outer words through the reader return and the two
    existing replays of the vector store and the tail jump. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64CheckAPinStart X64PresizeFrame X64InternCallBytes X64InternEntryBytes
  X64InternEntrySteps X64InternNanonBytes X64InternNanonHead X64NanonPushMemory
  X64RomNamesHead X64RomNameBytes X64RomParentSteps X64RomStringCallRun
  X64DriverRomStringCall X64RomEqOrigin X64RomEqCaller X64RomEqRun
  X64RomVectorBytes X64RomVectorMemory X64RomVectorSteps X64RomVectorStore
  X64RomVectorTail X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  X64CodeOverlay X64InternalImage X64AbiMemRelHidden X64RomPairFrame
  X64ReservedTrace X64RomReturnOrigin X64RomReturnVector X64CheckAOrigin X64CheckAOuter AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames
  X64CheckAPinStart X64PresizeFrame X64InternCallBytes X64InternEntryBytes
  X64InternEntrySteps X64InternNanonBytes X64InternNanonHead X64NanonPushMemory
  X64RomNamesHead X64RomNameBytes X64RomParentSteps X64RomStringCallRun
  X64DriverRomStringCall X64RomEqOrigin X64RomEqCaller X64RomEqRun
  X64RomVectorBytes X64RomVectorMemory X64RomVectorSteps X64RomVectorStore
  X64RomVectorTail X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  X64CodeOverlay X64InternalImage X64AbiMemRelHidden X64RomPairFrame
  X64ReservedTrace X64RomReturnOrigin X64RomReturnVector X64CheckAOrigin X64CheckAOuter AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAVector.
Local Opaque load X64.store checkerTable resume drive numericExecute.

Lemma reader_outer b G input pins origin v m out :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable ->
  OuterSlots b G origin -> X64CheckAOuter.Slots b G origin ->
  StringEntryResult b G input pins origin v ->
  RomEqResult b G m v out -> X64CheckAOuter.Slots b G (machine out).
Proof.
  intros Layout Size Table Slots Old Entry Result.
  pose proof (outer_space _ _ _ Slots) as Initial.
  pose proof (eq_space _ _ _ _ _ Result) as Final.
  pose proof (eq_post _ _ _ _ _ Result) as Post.
  refine (X64CheckAOuter.bytes b G origin (machine out) Layout Size Old _).
  intros q Stack Above.
  transitivity (dmem (machine v) q).
  - apply (pres_outside (tp_memory Post)).
    unfold WritableAddress, Writable. intros [[Low High]|[Array|[Res|Global]]].
    + pose proof (tp_stack Post) as Top. lia.
    + exact (@layout_stack_array G Layout _ Stack Array).
    + exact (@layout_table_stack G Layout _ (result_in_table Res) Stack).
    + exact (@layout_table_stack G Layout _ (global_in_table Global) Stack).
  - exact (entry_keeps b G input pins origin v q Layout Table Slots Entry Stack ltac:(lia)).
Qed.

Lemma outer_words b G input pins w r t y bits v mid m out :
  Setup b G -> InternNanonOffStack b G -> OuterAtMiss b G input pins y ->
  NumericStringCall b G input pins w r t y bits v mid ->
  RomEqResult b G m v out ->
  ReturnedSlots b G (machine out) /\ X64CheckAOuter.Slots b G (machine out).
Proof.
  intros [Layout Size Table Apart Low High] Off Saved Call Eq.
  assert (Fits : InternNanonFits b) by (unfold InternNanonFits; lia).
  pose proof (suffix_slots b G input pins w r t y bits v mid Layout Table Fits Off
    (saved_origin _ _ _ _ _ (saved_return _ _ _ _ _ Saved)) Call) as Slots.
  pose proof (suffix_outer b G input pins w r t y bits v mid Layout Size Table Fits Off
    Saved Call) as Old.
  pose proof (sc_result _ _ _ _ _ _ _ _ _ _ _ Call) as Entry.
  split.
  - exact (return_slots b G input pins _ v m out Layout Table Slots Entry Eq).
  - exact (reader_outer b G input pins _ v m out Layout Size Table Slots Old Entry Eq).
Qed.

Local Lemma local_above G d i v q :
  LayoutOk G -> FrameBounds G d 5 -> (i + 8 <= 40)%nat ->
  U (regs d RSP) + 40 <= U q -> dmem (pinWrite d i v) q = dmem d q.
Proof.
  intros Layout Bounds I Above. apply pin_write_outside.
  intros [j [J Eq]]. subst q. rewrite offset_add in Above.
  pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
  unfold FrameBounds, frameTop in Bounds.
  unfold offset in Above. rewrite U_W, Z.mod_small in Above by lia. lia.
Qed.

Local Lemma saved_above G d q :
  LayoutOk G -> FrameBounds G d 5 -> U (regs d RSP) + 40 <= U q ->
  dmem (savedBoth d) q = dmem d q.
Proof.
  intros Layout Bounds Above. transitivity (dmem (savedHandle d) q).
  - exact (local_above G (savedHandle d) 0 (W 12) q Layout Bounds ltac:(lia) Above).
  - exact (local_above G d 24 (W 67108864) q Layout Bounds ltac:(lia) Above).
Qed.

Local Lemma write_memory G x y :
  dmem x = dmem y -> dmem (vectorWrite G x) = dmem (vectorWrite G y).
Proof.
  intro Same. unfold vectorWrite, heapWrite. cbn [setMem dmem].
  rewrite Same. reflexivity.
Qed.

Local Lemma store_memory b G d len :
  dmem (machine (atStore b G d len)) = dmem (vectorWrite G (savedBoth d)).
Proof.
  assert (Written : forall t, dmem (written G t len) = dmem (vectorWrite G t)).
  { intro t. unfold written. apply write_memory. reflexivity. }
  exact (Written (savedBoth d)).
Qed.

Lemma vector_outer b G m d len :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable ->
  FrameBounds G d 5 -> U (regs d RSP) - Z.of_nat (stackLow G) = 1073741664 ->
  MemRel G m (dmem d) -> VectorRoom m -> X64CheckAOuter.Slots b G d ->
  X64CheckAOuter.Slots b G (machine (atStore b G d len)).
Proof.
  intros Layout Size Table Bounds Space M [_ [Fit _]] Old.
  pose proof (proj1 reserved_location) as Dom. rewrite <- Table in Dom.
  refine (X64CheckAOuter.bytes b G d _ Layout Size Old _).
  intros q Stack Above. rewrite store_memory.
  transitivity (dmem (savedBoth d) q).
  - exact (stack_cell G m d (savedBoth d) 128 1 (W 67108864) q
      Layout M Dom Fit Stack).
  - exact (saved_above G d q Layout Bounds ltac:(lia)).
Qed.

Theorem after_outer_vector b G m v out bits s more z last :
  Setup b G -> VectorRoom m ->
  RomEqResult b G m v out -> ReturnedSlots b G (machine out) ->
  X64CheckAOuter.Slots b G (machine out) ->
  drive numericExecute 8 out bits = Some (s,more) ->
  Stored b G m (machine out) s ->
  drive numericExecute 9 s more = Some (z,last) ->
  TailResult b G m (machine out) 9 z ->
  X64CheckAOuter.Slots b G (machine z).
Proof.
  intros SetupOk Room Eq Slots Old Write Store Jump Tail.
  destruct (tr_branch _ _ _ _ _ _ Tail) as [[Bad _]|[_ [Pos [_ [Dist _]]]]];
    [discriminate|].
  pose proof (replay_store _ _ _ _ _ _ _ _ SetupOk Room Eq Slots Write) as Exact.
  pose proof (replay_jump _ _ _ _ _ _ _ _ SetupOk Store Pos Jump) as Memory.
  assert (Saved : X64CheckAOuter.Slots b G (machine s)).
  { rewrite Exact. exact (vector_outer b G m (machine out) (vectorLen m)
      (su_layout _ _ SetupOk) (su_size _ _ SetupOk) (su_table _ _ SetupOk)
      (rs_bounds _ _ _ Slots) (eq_space _ _ _ _ _ Eq) (eq_mem _ _ _ _ _ Eq) Room Old). }
  unfold X64CheckAOuter.Slots. rewrite Memory. exact Saved.
Qed.
End X64CheckAVector.
