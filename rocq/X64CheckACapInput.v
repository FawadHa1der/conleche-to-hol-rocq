(** The check_a machine state already determines the stack guard and the
    fuel branch. MemRel supplies both the spill slot and the CALL push
    slot. Both writes preserve the represented heap and all code outside
    the internal stack. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64FullFrame X64CallHoare X64CheckModeBytes X64CheckModeRun
  X64CheckModeEntry X64CheckACapBytes X64CheckACapRun AguaL AguaLCompilerLeaf
  AguaLCompilerFuel AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalSeparation AguaLPhysicalMemoryFrame
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLPhysicalCallPush.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64FullFrame X64CallHoare X64CheckModeBytes X64CheckModeRun
  X64CheckModeEntry X64CheckACapBytes X64CheckACapRun AguaLCompilerLeaf
  AguaLCompilerFuel AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalSeparation AguaLPhysicalMemoryFrame
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckACapInput.

Definition CapOffStack b G :=
  forall i, (i < 42)%nat -> ~ InStack G (Z.to_nat (U (capOffset b i))).

Local Lemma stack_low_value G :
  LayoutOk G -> U (address (stackLow G)) = Z.of_nat (stackLow G).
Proof.
  intro L. apply address_value.
  pose proof (layout_stack_order L). pose proof (layout_stack_end L). lia.
Qed.

Lemma cap_distance b G sp ready m before initial :
  LayoutOk G -> AtCheckA b G sp ready m before initial ->
  U (regs (machine initial) RSP) - Z.of_nat (stackLow G) = 1073741816.
Proof.
  intros Layout Entry.
  pose proof (branch_distance b G sp ready m before initial Entry) as Dist.
  pose proof (branch_bounds b G sp ready m before initial Entry) as [Low _].
  destruct (branch_execution b G sp ready m before initial Entry)
    as [_ _ _ Distance Stack _ _ _ _].
  rewrite Distance, <- Stack, sub_unsigned, (@stack_low_value G Layout) in Dist.
  pose proof (U_range (regs (machine initial) RSP)).
  rewrite Z.mod_small in Dist by lia. exact Dist.
Qed.

Lemma cap_locals_bounds G d limit :
  FrameBounds G d 0 -> Z.of_nat (stackLow G) + 128 <= U (regs d RSP) ->
  FrameBounds G (capLocals d limit) 7 /\ CallRoom G (capLocals d limit).
Proof.
  intros Bounds Space.
  assert (New : U (regs (capLocals d limit) RSP) = U (regs d RSP) - 56).
  { change (U (sub (regs d RSP) (W 56)) = U (regs d RSP) - 56).
    apply subtract_small. lia. }
  unfold FrameBounds, frameTop in Bounds. unfold FrameBounds, frameTop, CallRoom.
  rewrite New. lia.
Qed.

Lemma cap_spill_region G l :
  LayoutOk G -> FrameBounds G l 7 -> StackAddresses G (region (regs l RSP) 8).
Proof.
  intros Layout Bounds q [i [I Eq]]. subst q.
  rewrite (@frame_offset_coordinate G l 7 i Layout Bounds ltac:(lia)).
  exact (@frame_byte_stack G l 7 i Bounds ltac:(lia)).
Qed.

Lemma cap_inputs b G sp ready m before initial :
  LayoutOk G -> AtCheckA b G sp ready m before initial -> CapOffStack b G ->
  let limit := address (stackLow G) in
  let l := capLocals (machine initial) limit in
  CapInput b (machine initial) limit /\ FrameBounds G l 7 /\ CallRoom G l.
Proof.
  intros Layout Entry Outside limit l.
  pose proof (branch_memory b G sp ready m before initial Entry) as Memory.
  pose proof (branch_bounds b G sp ready m before initial Entry) as Bounds.
  pose proof (branch_table b G sp ready m before initial Entry) as Table.
  pose proof (cap_distance b G sp ready m before initial Layout Entry) as Space.
  destruct (cap_locals_bounds G (machine initial) limit Bounds ltac:(lia)) as [Local Room].
  change (FrameBounds G l 7) in Local. change (CallRoom G l) in Room.
  pose proof (cap_spill_region G l Layout Local) as Region.
  split; [constructor|exact (conj Local Room)].
  - change (load 8 (dmem (machine initial)) (descriptor (machine initial) 8) = Some (U limit)).
    rewrite (@descriptor_table_cell G (machine initial) 8 Table). exact (mem_limit Memory).
  - unfold limit. rewrite (@stack_low_value G Layout). lia.
  - rewrite (branch_fuel b G sp ready m before initial Entry). lia.
  - change (exists old, load 8 (dmem (machine initial)) (regs l RSP) = Some old).
    apply load_owned. intros i I.
    rewrite <- (address_coordinate (offset (regs l RSP) i)). apply (mem_stack Memory).
    apply Region. exists i. split; [exact I|reflexivity].
  - change (CapApart b (regs l RSP)). intros i j I J Same.
    apply (Outside i I). apply Region. exists j. split; assumption.
  - exact (@call_owned G m l 7 Layout Memory Local Room).
Qed.

Lemma cap_spill_memory G m l :
  LayoutOk G -> MemRel G m (dmem l) -> FrameBounds G l 7 ->
  MemRel G m (dmem (capSpilled l)).
Proof.
  intros Layout Memory Bounds.
  eapply physical_memory_frame with (d:=l) (A:=region (regs l RSP) 8).
  - exact Layout.
  - exact Memory.
  - exact (cap_spill_region G l Layout Bounds).
  - apply frame_store.
  - apply store_ownership.
Qed.

(** The pushed return word and the RDI spill are adjacent. Even modular
    addresses distinguish the byte ranges at offsets 0 and 8. *)
Lemma cap_spill_readback l ret :
  let t := burned (capSpilled l) in
  load 8 (dmem (callState t ret)) (offset (regs (callState t ret) RSP) 8) =
    Some (U (regs l RDI)).
Proof.
  intro t. rewrite call_stack.
  assert (Next : offset (callSP t) 8 = regs l RSP).
  { change (add (callSP t) (W 8) = regs t RSP). apply call_return_stack. }
  change (load 8 (store 8 (dmem t) (callSP t) (U ret)) (offset (callSP t) 8) =
    Some (U (regs l RDI))).
  rewrite store_preserves_disjoint_word.
  - rewrite Next. change (load 8 (store 8 (dmem l) (regs l RSP) (U (regs l RDI)))
      (regs l RSP) = Some (U (regs l RDI))).
    apply load_store_word.
  - rewrite <- (offset_zero (callSP t)) at 1.
    exact (@array_words_disjoint (callSP t) 0 1
      ltac:(unfold wordModulus; lia) ltac:(unfold wordModulus; lia) ltac:(lia)).
Qed.

Lemma cap_outside_frame G l ret q :
  LayoutOk G -> FrameBounds G l 7 -> CallRoom G l -> ~ InStack G (Z.to_nat (U q)) ->
  dmem (callState (burned (capSpilled l)) ret) q = dmem l q.
Proof.
  intros Layout Bounds Room Outside.
  rewrite (full_memory (call_effects (burned (capSpilled l)) ret)).
  - change (dmem (capSpilled l) q = dmem l q).
    apply (frame_memory (frame_store 8 l (regs l RSP) (U (regs l RDI)))).
    intro Store. exact (Outside (cap_spill_region G l Layout Bounds q Store)).
  - intro Push. apply Outside. exact (@call_region_stack G l 7 Bounds Room q Push).
Qed.

Record AtCapCheck b G m origin s : Prop := {
  cap_target : pc s = capPC b;
  cap_exact : machine s = capState b origin (address (stackLow G));
  cap_memory : MemRel G m (dmem (machine s));
  cap_bounds : FrameBounds G (machine s) 0;
  cap_stack : U (regs (machine s) RSP) = U (regs origin RSP) - 64;
  cap_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  cap_remaining : U (regs (machine s) R14) = 4611686018427387899;
  cap_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U (afterCapCall b));
  cap_argument : load 8 (dmem (machine s)) (offset (regs (machine s) RSP) 8) =
    Some (U (regs origin RDI));
  cap_zero : regs origin RDI = W 0;
  cap_frame : forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine s) q = dmem origin q;
  cap_vectors : zmms (machine s) = zmms origin;
  cap_others : forall r, r <> RAX -> r <> RSP -> r <> R14 ->
    regs (machine s) r = regs origin r
}.

Lemma cap_registers b d limit r : r <> RAX -> r <> RSP -> r <> R14 ->
  regs (capState b d limit) r = regs d r.
Proof.
  intros A P F. unfold capState, capPrepared. rewrite call_register by exact P.
  rewrite burned_frame by exact F. unfold capSpilled, capLocals, capReserved, capTested.
  cbn [regs setReg setMem setFlags]. now repeat rewrite putReg_other by assumption.
Qed.

Lemma cap_prepared_push G m l ret :
  LayoutOk G -> MemRel G m (dmem (capSpilled l)) -> FrameBounds G l 7 ->
  CallRoom G l ->
  let t := callState (burned (capSpilled l)) ret in
  MemRel G m (dmem t) /\ FrameBounds G t 0.
Proof.
  intros Layout Spill Bounds Room.
  apply (@physical_call_push G m (burned (capSpilled l)) 7 ret).
  - exact Layout.
  - rewrite burned_memory. exact Spill.
  - unfold FrameBounds, frameTop. rewrite burned_frame by discriminate. exact Bounds.
  - unfold CallRoom. rewrite burned_frame by discriminate. exact Room.
Qed.

Lemma cap_handoff b G sp ready m before initial :
  LayoutOk G -> AtCheckA b G sp ready m before initial ->
  let limit := address (stackLow G) in
  let l := capLocals (machine initial) limit in
  FrameBounds G l 7 -> CallRoom G l ->
  AtCapCheck b G m (machine initial) (State (capState b (machine initial) limit) (capPC b)).
Proof.
  intros Layout Entry limit l Bounds Room.
  pose proof (branch_memory b G sp ready m before initial Entry) as Memory.
  pose proof (branch_fuel b G sp ready m before initial Entry) as Fuel.
  pose proof (cap_distance b G sp ready m before initial Layout Entry) as Space.
  pose proof (cap_spill_memory G m l Layout Memory Bounds) as Spill.
  destruct (cap_prepared_push G m l (afterCapCall b)
    Layout Spill Bounds Room) as [Heap Frame].
  constructor.
  - reflexivity.
  - reflexivity.
  - exact Heap.
  - exact Frame.
  - change (U (callSP l) = U (regs (machine initial) RSP) - 64).
    rewrite (@call_sp_unsigned G l Room).
    change (U (sub (regs (machine initial) RSP) (W 56)) - 8 =
      U (regs (machine initial) RSP) - 64).
    rewrite subtract_small by lia. lia.
  - exact (branch_table b G sp ready m before initial Entry).
  - cbn [machine]. unfold capState, capPrepared. rewrite call_register by discriminate.
    assert (Value : U (regs (capSpilled l) R14) = 4611686018427387900) by exact Fuel.
    assert (Pos : 0 < U (regs (capSpilled l) R14)) by (rewrite Value; lia).
    rewrite burned_positive_value by exact Pos.
    exact (f_equal (fun fuel => fuel - 1) Value).
  - exact (call_return_word (burned (capSpilled l)) (afterCapCall b)).
  - exact (cap_spill_readback l (afterCapCall b)).
  - exact (mode3_argument _ _ _ _ (branch_execution b G sp ready m before initial Entry)).
  - intros q Outside. exact (cap_outside_frame G l (afterCapCall b) q Layout Bounds Room Outside).
  - reflexivity.
  - intros r A P F. exact (cap_registers b (machine initial) limit r A P F).
Qed.

Theorem at_check_a_to_cap b G sp ready m before initial :
  LayoutOk G -> AtCheckA b G sp ready m before initial ->
  CapImage b (dmem (machine initial)) -> CapOffStack b G ->
  capRun b 9 (AtCapCheck b G m (machine initial)) initial.
Proof.
  intros Layout Entry Image Outside.
  destruct (cap_inputs b G sp ready m before initial Layout Entry Outside)
    as [Input [Bounds Room]].
  pose proof (cap_handoff b G sp ready m before initial Layout Entry Bounds Room) as Post.
  pose proof (mode3_target _ _ _ _ (branch_execution b G sp ready m before initial Entry)) as PC.
  destruct initial as [d here]. cbn [pc] in PC. subst here.
  exact (check_a_cap_path b d (address (stackLow G)) (AtCapCheck b G m d) Image Input Post).
Qed.

End X64CheckACapInput.
Print Assumptions X64CheckACapInput.at_check_a_to_cap.
