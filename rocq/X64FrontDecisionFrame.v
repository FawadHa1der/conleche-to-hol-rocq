(** The seven-word check_a frame is above the current RSP. Its last
    eight owned bytes give a readable return PC even before specializing
    it to the one saved on dispatch. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64CheckAPinStart X64RomNamesHead X64RomNamesDispatch X64RomEqFrame X64RomPairFrame
  X64ReservedSlots X64ReservedTrace X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64InternCallBytes X64FrontCallBytes X64FrontCallFrame X64FrontDecisionBytes X64FrontDecisionSteps
  X64MemoryOwnership X64LoadRange X64CheckerCallBytes AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLProtectedMemory AguaLReservedTail.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64CheckAPinStart
  X64RomNamesHead X64RomNamesDispatch X64RomEqFrame X64RomPairFrame
  X64ReservedSlots X64ReservedTrace X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64InternCallBytes X64FrontCallBytes X64FrontCallFrame X64FrontDecisionBytes X64FrontDecisionSteps
  X64MemoryOwnership X64LoadRange X64CheckerCallBytes AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLProtectedMemory AguaLReservedTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64FrontDecisionFrame.
Local Opaque load X64.store.

Lemma return_word G h d :
  LayoutOk G -> FrameBounds G d 7 -> MemRel G h (dmem d) ->
  exists ret, NameSlot d 7 ret.
Proof.
  intros Layout Bounds M.
  assert (Own : slotOwned d 7).
  { unfold slotOwned. apply load_owned. intros i I.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) (8*7)) i)).
    apply (mem_stack M). rewrite offset_add.
    unfold InStack, offset. rewrite U_W.
    pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
    unfold FrameBounds, frameTop in Bounds.
    rewrite Z.mod_small by lia. lia. }
  destruct Own as [v Read]. exists (W v).
  unfold NameSlot. rewrite (@load_word_range _ _ _ Read). exact Read.
Qed.

Lemma name_unique d i a b : NameSlot d i a -> NameSlot d i b -> a = b.
Proof.
  unfold NameSlot. intros A B. rewrite A in B. injection B as Same.
  rewrite <- (W_U a), <- (W_U b), Same. reflexivity.
Qed.

Lemma decision_keeps d i v :
  (i <= 7)%nat -> i <> 1%nat -> NameSlot d i v -> NameSlot (slotSaved d 1) i v.
Proof.
  intros I Diff Read. unfold NameSlot, slotSaved in *. cbn [pinWrite setMem dmem regs].
  rewrite (@store_preserves_other_array_word (dmem d) (regs d RSP) 1 i (regs d RAX))
    by (unfold wordModulus; lia).
  exact Read.
Qed.

Lemma rejected_sp d : regs (rejected d) RSP = add (add (W 56) (regs d RSP)) (W 8).
Proof. reflexivity. Qed.
Lemma rejected_unsigned G d :
  LayoutOk G -> FrameBounds G d 7 -> U (regs (rejected d) RSP) = U (regs d RSP) + 64.
Proof.
  intros Layout Bounds. rewrite rejected_sp, !add_unsigned.
  change (U (W 56)) with 56. change (U (W 8)) with 8.
  pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
  unfold FrameBounds, frameTop in Bounds.
  rewrite (Z.mod_small (56 + U (regs d RSP))) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

Record Rejected b G h d s : Prop := {
  rej_pc : NameSlot d 7 (pc s);
  rej_rax : regs (machine s) RAX = W 1;
  rej_memory : MemRel G h (dmem (machine s));
  rej_image : LoadedImage (checkerImage b) (dmem (machine s));
  rej_space : Distance G (machine s) = 1073741824;
  rej_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  rej_fuel : regs (machine s) R14 = regs d R14;
  rej_post : TPost G 7 d (machine s)
}.

Lemma rejected_result b G h d ret :
  LayoutOk G -> FrameBounds G d 7 -> Distance G d = 1073741760 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> NameSlot d 7 ret ->
  MemRel G h (dmem (slotSaved d 1)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 1)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d 1)) ->
  Rejected b G h d (State (rejected d) ret).
Proof.
  intros Layout Bounds Space Table Read Memory Image Keep.
  pose proof (rejected_unsigned G d Layout Bounds) as SP.
  constructor.
  - exact Read.
  - reflexivity.
  - exact Memory.
  - exact Image.
  - cbn [machine]. unfold Distance in Space |- *. rewrite SP. lia.
  - exact Table.
  - reflexivity.
  - cbn [machine]. constructor.
    + rewrite SP. unfold frameTop. pose proof (U_range (regs d RSP)). lia.
    + reflexivity.
    + reflexivity.
    + exact (Z.le_refl (U (regs d R14))).
    + exact (@pres_mono G (frameTop d 5) (frameTop d 7) (dmem d) (dmem (slotSaved d 1))
        Keep ltac:(unfold frameTop; lia)).
Qed.

Lemma rejected_at b G h d s ret :
  Rejected b G h d s -> NameSlot d 7 ret -> pc s = ret.
Proof.
  intros Result Return.
  exact (name_unique d 7 (pc s) ret (rej_pc _ _ _ _ _ Result) Return).
Qed.

Definition PrepareZero b G h d s :=
  s = State (counted d) (exhaustedPC b) /\ U (regs d R14) = 0 /\
  pc s = exhaustedPC b /\ regs (machine s) R14 = sub (regs d R14) (W 1) /\
  status (machine s) = fuelFlags d /\ test CB (status (machine s)) = true /\
  regs (machine s) RSP = regs d RSP /\
  MemRel G h (dmem (machine s)) /\ LoadedImage (checkerImage b) (dmem (machine s)) /\
  NameSlot (machine s) 1 (regs d RAX) /\ GPost G (frameTop d 7) d (machine s).

Lemma prepare_zero b G h d :
  U (regs d R14) = 0 ->
  MemRel G h (dmem (slotSaved d 1)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 1)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d 1)) ->
  PrepareZero b G h d (State (counted d) (exhaustedPC b)).
Proof.
  intros Zero Memory Image Keep.
  assert (Carry : test CB (status (counted d)) = true).
  { rewrite prepare_flag, Zero. reflexivity. }
  split; [reflexivity|]. split; [exact Zero|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Carry|].
  split; [reflexivity|]. split; [exact Memory|]. split; [exact Image|].
  split; [exact (saved_slot d 1 (counted d) 1 _ eq_refl eq_refl (name_slot_store d 1 (regs d RAX)))|].
  constructor; [reflexivity|].
  eapply pres_mono; [exact Keep|unfold frameTop; lia].
Qed.

Record PrepareEntry b G h d s : Prop := {
  pe_state : s = preparing b d;
  pe_pc : pc s = preparePC b;
  pe_image : LoadedImage (checkerImage b) (dmem (machine s));
  pe_memory : MemRel G h (dmem (machine s));
  pe_bounds : FrameBounds G (machine s) 0;
  pe_space : Distance G (machine s) = 1073741752;
  pe_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  pe_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U (afterPrepare b));
  pe_positive : 0 < U (regs d R14);
  pe_burn : U (regs (machine s) R14) = U (regs d R14) - 1;
  pe_flags : status (machine s) = fuelFlags d;
  pe_no_carry : test CB (status (machine s)) = false;
  pe_local : NameSlot (machine s) 2 (regs d RAX);
  pe_above : forall q, U (regs d RSP) <= U q ->
    dmem (machine s) q = dmem (slotSaved d 1) q
}.

Local Lemma pushed_return s t ret :
  machine s = t -> load 8 (dmem t) (regs t RSP) = Some (U ret) ->
  load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret).
Proof. intros Exact Read. rewrite Exact. exact Read. Qed.

Local Lemma prepare_from_state b G h d t s :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741760 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (slotSaved d 1)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 1)) ->
  s = preparing b d -> pc s = preparePC b -> machine s = callState t (afterPrepare b) ->
  regs t RSP = regs d RSP -> dmem t = dmem (slotSaved d 1) ->
  regs t R15 = regs d R15 -> U (regs t R14) = U (regs d R14) - 1 ->
  status t = fuelFlags d -> test CB (status t) = false ->
  PrepareEntry b G h d s.
Proof.
  intros Layout Apart Bounds Room Space Table Pos Memory Image
    StateEq PC Result SP Same Base Burn Flags Carry.
  assert (StackT : FrameBounds G t 5).
  { unfold FrameBounds, frameTop. rewrite SP. exact Bounds. }
  assert (RoomT : CallRoom G t).
  { unfold CallRoom. rewrite SP. exact Room. }
  assert (Dist : Distance G (callState t (afterPrepare b)) = 1073741752).
  { unfold Distance in Space |- *. rewrite call_stack, (@call_sp_unsigned G t RoomT), SP. lia. }
  assert (Kept : forall r, r <> RSP -> regs (machine s) r = regs t r).
  { intros r Other. rewrite Result. exact (@call_register t (afterPrepare b) r Other). }
  assert (Status : status (machine s) = status t) by (rewrite Result; reflexivity).
  rewrite <- Same in Memory, Image.
  destruct (@physical_call_push G h t 5 (afterPrepare b) Layout Memory StackT RoomT) as [Mem Stack].
  pose proof (push_image b G t (afterPrepare b) StackT RoomT Apart Image) as Loaded.
  pose proof (pushed_return s (callState t (afterPrepare b)) (afterPrepare b) Result (@call_return_word t (afterPrepare b))) as Ret.
  pose proof (name_call_slot t (afterPrepare b) 1 (regs d RAX) ltac:(lia)
    (saved_slot d 1 t 1 _ SP Same (name_slot_store d 1 (regs d RAX)))) as LocalWord.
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
    apply (@call_preserves_above G t (afterPrepare b) q RoomT). now rewrite SP.
Qed.

Lemma prepare_entry b G h d :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741760 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (slotSaved d 1)) -> LoadedImage (checkerImage b) (dmem (slotSaved d 1)) ->
  PrepareEntry b G h d (preparing b d).
Proof.
  intros Layout Apart Bounds Room Space Table Pos Memory Image.
  refine (prepare_from_state b G h d (counted d) (preparing b d)
    Layout Apart Bounds Room Space Table Pos Memory Image eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl (burned_positive_value (tested d) Pos) eq_refl _).
  rewrite prepare_flag. apply Z.eqb_neq. lia.
Qed.

End X64FrontDecisionFrame.
