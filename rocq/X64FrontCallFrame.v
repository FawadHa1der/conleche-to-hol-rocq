(** check_a has a seven-word caller frame. Slot 2 receives RAX.
    Preserve all other locals, in particular the mode argument at 0
    and the return word at 7. Use only the shorter prefix of the frame
    when applying spill_result and push_image. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64CheckAPinStart X64RomNamesHead X64RomNamesDispatch X64RomEqFrame X64RomPairFrame
  X64ReservedSlots X64ReservedTrace X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64InternCallBytes X64RomPublishResult AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLProtectedMemory AguaLReservedTail.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64CheckAPinStart
  X64RomNamesHead X64RomNamesDispatch X64RomEqFrame X64RomPairFrame
  X64ReservedSlots X64ReservedTrace X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64InternCallBytes X64RomPublishResult AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLProtectedMemory AguaLReservedTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64FrontCallFrame.
Local Opaque load X64.store written.

Record CallerAt b G p h u : Prop := {
  fc_pc : pc u = p;
  fc_memory : MemRel G h (dmem (machine u));
  fc_image : LoadedImage (checkerImage b) (dmem (machine u));
  fc_space : Distance G (machine u) = 1073741760;
  fc_table : U (regs (machine u) R15) = Z.of_nat (tableAddress G);
  fc_fuel : U (regs (machine u) R14) <= 4611686018427366514
}.

Lemma published_caller b G m d ls zero u :
  Published b G m d ls zero (afterInternCall b) u ->
  U (regs (machine u) R14) <= 4611686018427366514 ->
  CallerAt b G (afterInternCall b) (written m ls zero (regs d RAX)) u.
Proof.
  intros [PC _ Memory Image Space Base _ _ _ _] Bound.
  constructor; assumption.
Qed.

Lemma check_frame G d :
  StackSize G -> Distance G d = 1073741760 ->
  FrameBounds G d 7 /\ FrameBounds G d 5 /\ CallRoom G d.
Proof.
  unfold StackSize, Distance, FrameBounds, frameTop, CallRoom.
  pose proof (U_range (regs d RSP)). lia.
Qed.

Definition checked d := burned (slotSaved d 2).
Definition called dest ret d := State (callState (checked d) ret) dest.
Lemma counter_test d : test CB (status (checked d)) = Z.eqb (U (regs d R14)) 0.
Proof. exact (empty_carry (slotSaved d 2)). Qed.

Record NullaryEntry b G h dest ret d s : Prop := {
  ne_state : s = called dest ret d;
  ne_pc : pc s = dest;
  ne_image : LoadedImage (checkerImage b) (dmem (machine s));
  ne_memory : MemRel G h (dmem (machine s));
  ne_bounds : FrameBounds G (machine s) 0;
  ne_space : Distance G (machine s) = 1073741752;
  ne_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  ne_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret);
  ne_positive : 0 < U (regs d R14);
  ne_burn : U (regs (machine s) R14) = U (regs d R14) - 1;
  ne_flags : status (machine s) = fuelFlags d;
  ne_no_carry : test CB (status (machine s)) = false;
  ne_local : NameSlot (machine s) 3 (regs d RAX);
  ne_above : forall q, U (regs d RSP) <= U q ->
    dmem (machine s) q = dmem (slotSaved d 2) q
}.

Local Lemma pushed_return s t ret :
  machine s = t -> load 8 (dmem t) (regs t RSP) = Some (U ret) ->
  load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret).
Proof. intros Exact Read. rewrite Exact. exact Read. Qed.

Local Lemma enter_from_state b G h dest ret d t s :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741760 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (slotSaved d 2)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 2)) ->
  s = called dest ret d -> pc s = dest -> machine s = callState t ret ->
  regs t RSP = regs d RSP -> dmem t = dmem (slotSaved d 2) ->
  regs t R15 = regs d R15 -> U (regs t R14) = U (regs d R14) - 1 ->
  status t = fuelFlags d -> test CB (status t) = false ->
  NullaryEntry b G h dest ret d s.
Proof.
  intros Layout Apart Bounds Room Space Table Pos Memory Image
    StateEq PC Result SP Same Base Burn Flags Carry.
  assert (StackT : FrameBounds G t 5).
  { unfold FrameBounds, frameTop. rewrite SP. exact Bounds. }
  assert (RoomT : CallRoom G t).
  { unfold CallRoom. rewrite SP. exact Room. }
  assert (Dist : Distance G (callState t ret) = 1073741752).
  { unfold Distance in Space |- *. rewrite call_stack, (@call_sp_unsigned G t RoomT), SP. lia. }
  assert (Kept : forall r, r <> RSP -> regs (machine s) r = regs t r).
  { intros r Other. rewrite Result. exact (@call_register t ret r Other). }
  assert (Status : status (machine s) = status t) by (rewrite Result; reflexivity).
  rewrite <- Same in Memory, Image.
  destruct (@physical_call_push G h t 5 ret Layout Memory StackT RoomT) as [Mem Stack].
  pose proof (push_image b G t ret StackT RoomT Apart Image) as Loaded.
  pose proof (pushed_return s (callState t ret) ret Result (@call_return_word t ret)) as Ret.
  pose proof (name_call_slot t ret 2 (regs d RAX) ltac:(lia)
    (saved_slot d 2 t 2 _ SP Same (name_slot_store d 2 (regs d RAX)))) as LocalWord.
  rewrite <- Result in Mem, Stack, Loaded, Dist, LocalWord.
  constructor.
  - exact StateEq.
  - exact PC.
  - exact Loaded.
  - exact Mem.
  - exact Stack.
  - exact Dist.
  - rewrite (Kept R15 ltac:(discriminate)), Base. exact Table.
  - exact Ret.
  - exact Pos.
  - rewrite (Kept R14 ltac:(discriminate)). exact Burn.
  - exact (eq_trans Status Flags).
  - rewrite Status. exact Carry.
  - exact LocalWord.
  - intros q Above. rewrite Result, <- Same.
    apply (@call_preserves_above G t ret q RoomT). now rewrite SP.
Qed.

Lemma nullary_entry b G h dest ret d :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741760 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (slotSaved d 2)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 2)) ->
  NullaryEntry b G h dest ret d (called dest ret d).
Proof.
  intros Layout Apart Bounds Room Space Table Pos Memory Image.
  refine (enter_from_state b G h dest ret d (checked d) (called dest ret d)
    Layout Apart Bounds Room Space Table Pos Memory Image eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl (burned_positive_value (slotSaved d 2) Pos) eq_refl _).
  rewrite counter_test. apply Z.eqb_neq. lia.
Qed.

Record CallerLocals d u : Prop := {
  cl_sp : regs u RSP = regs d RSP;
  cl_fuel : U (regs u R14) <= U (regs d R14) - 1;
  cl_local : NameSlot u 2 (regs d RAX);
  cl_other : forall i v, (i <= 7)%nat -> i <> 2%nat -> NameSlot d i v -> NameSlot u i v
}.

Lemma other_local d i v :
  (i <= 7)%nat -> i <> 2%nat -> NameSlot d i v -> NameSlot (slotSaved d 2) i v.
Proof.
  intros I Diff Read. unfold NameSlot, slotSaved in *. cbn [pinWrite setMem dmem regs].
  rewrite (@store_preserves_other_array_word (dmem d) (regs d RSP) 2 i (regs d RAX))
    by (unfold wordModulus; lia).
  exact Read.
Qed.

Lemma restore_local b G h dest ret d s u i v :
  LayoutOk G -> FrameBounds G d 7 ->
  NullaryEntry b G h dest ret d s -> TPost G 0 (machine s) u ->
  regs u RSP = regs d RSP -> (i <= 7)%nat ->
  NameSlot (slotSaved d 2) i v -> NameSlot u i v.
Proof.
  intros Layout Bounds Entry Post SP I Read.
  change (load 8 (dmem (slotSaved d 2)) (offset (regs d RSP) (8*i)) = Some (U v)) in Read.
  unfold NameSlot. rewrite SP, <- Read. apply load_ext. intros k K. rewrite offset_add.
  pose (q := offset (regs d RSP) (8*i+k)).
  assert (Location : U q = U (regs d RSP) + Z.of_nat (8*i+k)).
  { unfold q, offset. rewrite U_W. apply Z.mod_small.
    pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
    unfold FrameBounds, frameTop in Bounds. lia. }
  assert (Stack : InStack G (Z.to_nat (U q))).
  { unfold FrameBounds, frameTop in Bounds. unfold InStack. lia. }
  change (dmem u q = dmem (slotSaved d 2) q).
  transitivity (dmem (machine s) q).
  - apply (pres_outside (tp_memory Post)).
    unfold WritableAddress, Writable. intros [[Low High]|[Array|[Res|Global]]].
    + pose proof (tp_stack Post) as Top. rewrite SP in Top. lia.
    + exact (@layout_stack_array G Layout _ Stack Array).
    + exact (@layout_table_stack G Layout _ (result_in_table Res) Stack).
    + exact (@layout_table_stack G Layout _ (global_in_table Global) Stack).
  - exact (ne_above _ _ _ _ _ _ _ Entry q ltac:(lia)).
Qed.

Lemma restore_caller b G p h dest ret v s u :
  Setup b G -> CallerAt b G p h v ->
  NullaryEntry b G h dest ret (machine v) s -> TPost G 0 (machine s) u ->
  CallerLocals (machine v) u.
Proof.
  intros [Layout Size _ _ _ _] Before Entry Post.
  pose proof (fc_space _ _ _ _ _ Before) as Space.
  pose proof (proj1 (check_frame G _ Size Space)) as Bounds.
  assert (SP : regs u RSP = regs (machine v) RSP).
  { pose proof (ne_space _ _ _ _ _ _ _ Entry) as Dist.
    rewrite <- (W_U (regs u RSP)), <- (W_U (regs (machine v) RSP)).
    f_equal. rewrite (restored_top _ _ _ Post). unfold Distance in Dist, Space. lia. }
  constructor.
  - exact SP.
  - rewrite <- (ne_burn _ _ _ _ _ _ _ Entry). exact (tp_fuel Post).
  - exact (restore_local _ _ _ _ _ _ _ _ 2 _ Layout Bounds Entry Post SP ltac:(lia)
      (name_slot_store (machine v) 2 (regs (machine v) RAX))).
  - intros i w I Diff Read.
    exact (restore_local _ _ _ _ _ _ _ _ i w Layout Bounds Entry Post SP I
      (other_local _ i w I Diff Read)).
Qed.
End X64FrontCallFrame.
