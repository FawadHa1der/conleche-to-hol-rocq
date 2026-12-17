(** A sibling call in check_a after argument setup. Only the return
    word is written by the CALL. Preserve all seven local words and the
    caller's own return word across ordinary callee returns. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64CheckAPinStart X64RomNamesHead X64RomNamesDispatch X64RomEqFrame X64RomPairFrame
  X64ReservedSlots X64ReservedTrace X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64InternCallBytes X64RomPublishResult X64FrontCallFrame AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLProtectedMemory AguaLReservedTail.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64CheckAPinStart
  X64RomNamesHead X64RomNamesDispatch X64RomEqFrame X64RomPairFrame
  X64ReservedSlots X64ReservedTrace X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64InternCallBytes X64RomPublishResult X64FrontCallFrame AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLProtectedMemory AguaLReservedTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckASibling.
Local Opaque load X64.store written.

Definition siblingState dest ret d := State (callState (burned d) ret) dest.

Record SiblingEntry b G h dest ret d s : Prop := {
  se_state : s = siblingState dest ret d;
  se_pc : pc s = dest;
  se_image : LoadedImage (checkerImage b) (dmem (machine s));
  se_memory : MemRel G h (dmem (machine s));
  se_bounds : FrameBounds G (machine s) 0;
  se_space : Distance G (machine s) = 1073741752;
  se_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  se_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret);
  se_positive : 0 < U (regs d R14);
  se_burn : U (regs (machine s) R14) = U (regs d R14) - 1;
  se_flags : status (machine s) = fuelFlags d;
  se_no_carry : test CB (status (machine s)) = false;
  se_other : forall r, r <> RSP -> r <> R14 -> regs (machine s) r = regs d r;
  se_above : forall q, U (regs d RSP) <= U q -> dmem (machine s) q = dmem d q
}.

Lemma sibling_entry b G h dest ret d :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741760 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem d) -> LoadedImage (checkerImage b) (dmem d) ->
  SiblingEntry b G h dest ret d (siblingState dest ret d).
Proof.
  intros Layout Apart Bounds Room Space Table Pos Memory Image.
  pose (t := burned d).
  assert (StackT : FrameBounds G t 5) by exact Bounds.
  assert (RoomT : CallRoom G t) by exact Room.
  destruct (@physical_call_push G h t 5 ret Layout Memory StackT RoomT) as [Mem Stack].
  pose proof (push_image b G t ret StackT RoomT Apart Image) as Loaded.
  assert (Other : forall r, r <> RSP -> r <> R14 -> regs (callState t ret) r = regs d r).
  { intros r SP Fuel. rewrite (@call_register t ret r SP). exact (@burned_frame d r Fuel). }
  constructor.
  - reflexivity.
  - reflexivity.
  - exact Loaded.
  - exact Mem.
  - exact Stack.
  - change (Distance G (callState t ret) = 1073741752).
    unfold Distance in Space |- *. rewrite call_stack, (@call_sp_unsigned G t RoomT).
    change (U (regs d RSP) - 8 - Z.of_nat (stackLow G) = 1073741752). lia.
  - exact (eq_trans (f_equal U (Other R15 ltac:(discriminate) ltac:(discriminate))) Table).
  - exact (@call_return_word t ret).
  - exact Pos.
  - change (U (regs (callState t ret) R14) = U (regs d R14) - 1).
    rewrite (@call_register t ret R14 ltac:(discriminate)). exact (burned_positive_value d Pos).
  - reflexivity.
  - change (test CB (status (burned d)) = false). rewrite empty_carry. apply Z.eqb_neq. lia.
  - exact Other.
  - intros q Above. exact (@call_preserves_above G t ret q RoomT Above).
Qed.

Lemma saved_word b G h dest ret d s u i v :
  LayoutOk G -> FrameBounds G d 7 ->
  SiblingEntry b G h dest ret d s -> TPost G 0 (machine s) u ->
  regs u RSP = regs d RSP -> (i <= 7)%nat ->
  NameSlot d i v -> NameSlot u i v.
Proof.
  intros Layout Bounds Entry Post SP I Read.
  change (load 8 (dmem d) (offset (regs d RSP) (8*i)) = Some (U v)) in Read.
  unfold NameSlot. rewrite SP, <- Read. apply load_ext. intros k K. rewrite offset_add.
  pose (q := offset (regs d RSP) (8*i+k)).
  assert (Location : U q = U (regs d RSP) + Z.of_nat (8*i+k)).
  { unfold q, offset. rewrite U_W. apply Z.mod_small.
    pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
    unfold FrameBounds, frameTop in Bounds. lia. }
  assert (Stack : InStack G (Z.to_nat (U q))).
  { unfold FrameBounds, frameTop in Bounds. unfold InStack. lia. }
  change (dmem u q = dmem d q).
  transitivity (dmem (machine s) q).
  - apply (pres_outside (tp_memory Post)).
    unfold WritableAddress, Writable. intros [[Low High]|[Array|[Res|Global]]].
    + pose proof (tp_stack Post) as Top. rewrite SP in Top. lia.
    + exact (@layout_stack_array G Layout _ Stack Array).
    + exact (@layout_table_stack G Layout _ (result_in_table Res) Stack).
    + exact (@layout_table_stack G Layout _ (global_in_table Global) Stack).
  - exact (se_above _ _ _ _ _ _ _ Entry q ltac:(lia)).
Qed.

Record SiblingLocals d u : Prop := {
  sl_stack : regs u RSP = regs d RSP;
  sl_fuel : U (regs u R14) <= U (regs d R14) - 1;
  sl_word : forall i v, (i <= 7)%nat -> NameSlot d i v -> NameSlot u i v
}.

Lemma sibling_restored b G p h dest ret v s u :
  Setup b G -> CallerAt b G p h v ->
  SiblingEntry b G h dest ret (machine v) s -> TPost G 0 (machine s) u ->
  SiblingLocals (machine v) u.
Proof.
  intros [Layout Size _ _ _ _] Before Entry Post.
  pose proof (fc_space _ _ _ _ _ Before) as Space.
  pose proof (proj1 (check_frame G _ Size Space)) as Bounds.
  assert (SP : regs u RSP = regs (machine v) RSP).
  { pose proof (se_space _ _ _ _ _ _ _ Entry) as Dist.
    rewrite <- (W_U (regs u RSP)), <- (W_U (regs (machine v) RSP)).
    f_equal. rewrite (restored_top _ _ _ Post). unfold Distance in Dist, Space. lia. }
  constructor.
  - exact SP.
  - rewrite <- (se_burn _ _ _ _ _ _ _ Entry). exact (tp_fuel Post).
  - intros i w I Read.
    exact (saved_word _ _ _ _ _ _ _ _ i w Layout Bounds Entry Post SP I Read).
Qed.
End X64CheckASibling.
