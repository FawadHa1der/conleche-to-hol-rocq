(** The first local now stores the cursor returned by the second
    traversal. Retain every higher caller word through the spill and the
    actual CALL, which pushes the rebased afterLs word below that local. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64CheckerCallBytes X64InternEntryBytes X64RomNamesHead X64RomNamesDispatch
  X64RomPairFrame X64RomLsBytes X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLPhysicalCallPush.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64CheckerCallBytes X64InternEntryBytes X64RomNamesHead X64RomNamesDispatch
  X64RomPairFrame X64RomLsBytes X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomLsFrame.
Local Opaque load X64.store.

Definition lsPointer d := setReg (saved d) RDI (W 0).
Definition lsArgsSet d := setReg (lsPointer d) R8 (W 0).
Definition lsBurn d := burned (lsArgsSet d).
Definition lsFlags d := subFlags (regs d R14) (W 1) (sub (regs d R14) (W 1)).
Definition lsEntered b d := State (callState (lsBurn d) (afterLs b)) (internLsPC b).
Definition lsExhausted b d := State (lsBurn d) (exhaustedPC b).

Lemma ls_carry d : test CB (status (lsBurn d)) = Z.eqb (U (regs d R14)) 0.
Proof. exact (empty_carry (lsArgsSet d)). Qed.

Record LsEntry b G h d s : Prop := {
  ls_state : s = lsEntered b d;
  ls_pc : pc s = internLsPC b;
  ls_image_loaded : LoadedImage (checkerImage b) (dmem (machine s));
  ls_memory : MemRel G h (dmem (machine s));
  ls_bounds : FrameBounds G (machine s) 0;
  ls_space : Distance G (machine s) = 1073741704;
  ls_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  ls_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U (afterLs b));
  ls_arg0 : regs (machine s) RDI = W 0;
  ls_arg1 : regs (machine s) R8 = W 0;
  ls_live : 0 < U (regs d R14);
  ls_fuel : U (regs (machine s) R14) = U (regs d R14) - 1;
  ls_flags : status (machine s) = lsFlags d;
  ls_no_carry : test CB (status (machine s)) = false;
  ls_local : NameSlot (machine s) 1 (regs d RAX);
  ls_above : forall j w, (1 <= j <= 5)%nat -> NameSlot d j w ->
    NameSlot (machine s) (Datatypes.S j) w
}.

Local Lemma ls_slots d t ret :
  regs t RSP = regs d RSP -> dmem t = dmem (saved d) ->
  NameSlot (callState t ret) 1 (regs d RAX) /\
  (forall j w, (1 <= j <= 5)%nat -> NameSlot d j w ->
    NameSlot (callState t ret) (Datatypes.S j) w).
Proof.
  intros SP Same. split.
  - refine (name_call_slot t ret 0 (regs d RAX) ltac:(lia) _).
    exact (pair_slot d t 0 (regs d RAX) SP Same (name_slot_store d 0 (regs d RAX))).
  - intros j w J Old. refine (name_call_slot t ret j w ltac:(lia) _).
    exact (pair_slot d t j w SP Same
      (name_slot_other d 0 j (regs d RAX) w ltac:(lia) ltac:(lia) ltac:(lia) Old)).
Qed.

Local Lemma ls_distance G t ret :
  CallRoom G t -> Distance G t = 1073741712 -> Distance G (callState t ret) = 1073741704.
Proof.
  intros Room Dist. unfold Distance in Dist |- *.
  rewrite call_stack, (@call_sp_unsigned G t Room). lia.
Qed.

(** Keep the actual stack load on an abstract machine while transporting
    it to the final state. This avoids reducing a load over two stores. *)
Local Lemma ls_return_at s u ret : machine s = u ->
  load 8 (dmem u) (regs u RSP) = Some (U ret) ->
  load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret).
Proof. intros At Word. rewrite At. exact Word. Qed.

Local Lemma ls_from_registers b G h d t s :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (saved d)) -> LoadedImage (checkerImage b) (dmem (saved d)) ->
  s = lsEntered b d -> pc s = internLsPC b -> machine s = callState t (afterLs b) ->
  regs t RSP = regs d RSP -> dmem t = dmem (saved d) ->
  regs t R15 = regs d R15 -> regs t RDI = W 0 -> regs t R8 = W 0 ->
  U (regs t R14) = U (regs d R14) - 1 ->
  status t = lsFlags d -> test CB (status t) = false ->
  LsEntry b G h d s.
Proof.
  intros Layout Apart Bounds Room Space Table Pos Memory Image
    StateEq PC Result SP Same Base Arg Size Burn Flags Carry.
  assert (StackT : FrameBounds G t 5).
  { unfold FrameBounds, frameTop. rewrite SP. exact Bounds. }
  assert (RoomT : CallRoom G t).
  { unfold CallRoom. rewrite SP. exact Room. }
  assert (SpaceT : Distance G t = 1073741712).
  { unfold Distance. rewrite SP. exact Space. }
  assert (Kept : forall r, r <> RSP -> regs (machine s) r = regs t r).
  { intros r Other. rewrite Result. exact (@call_register t (afterLs b) r Other). }
  assert (Status : status (machine s) = status t) by (rewrite Result; reflexivity).
  rewrite <- Same in Memory, Image.
  destruct (@physical_call_push G h t 5 (afterLs b) Layout Memory StackT RoomT)
    as [Mem Stack].
  pose proof (push_image b G t (afterLs b) StackT RoomT Apart Image) as Loaded.
  pose proof (ls_distance G t (afterLs b) RoomT SpaceT) as Dist.
  pose proof (ls_return_at s (callState t (afterLs b)) (afterLs b) Result
    (@call_return_word t (afterLs b))) as Ret.
  destruct (ls_slots d t (afterLs b) SP Same) as [Slot Above].
  rewrite <- Result in Mem, Stack, Loaded, Dist, Slot, Above.
  constructor.
  - exact StateEq.
  - exact PC.
  - exact Loaded.
  - exact Mem.
  - exact Stack.
  - exact Dist.
  - rewrite (Kept R15 ltac:(discriminate)), Base. exact Table.
  - exact Ret.
  - rewrite (Kept RDI ltac:(discriminate)). exact Arg.
  - rewrite (Kept R8 ltac:(discriminate)). exact Size.
  - exact Pos.
  - rewrite (Kept R14 ltac:(discriminate)). exact Burn.
  - exact (eq_trans Status Flags).
  - rewrite Status. exact Carry.
  - exact Slot.
  - exact Above.
Qed.

Theorem ls_entry b G h d :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (saved d)) -> LoadedImage (checkerImage b) (dmem (saved d)) ->
  LsEntry b G h d (lsEntered b d).
Proof.
  intros Layout Apart Bounds Room Space Table Pos Memory Image.
  assert (Carry : test CB (status (lsBurn d)) = false).
  { rewrite ls_carry. apply Z.eqb_neq. lia. }
  exact (ls_from_registers b G h d (lsBurn d) (lsEntered b d)
    Layout Apart Bounds Room Space Table Pos Memory Image
    eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl eq_refl
    (burned_positive_value (lsArgsSet d) Pos) eq_refl Carry).
Qed.

End X64RomLsFrame.
