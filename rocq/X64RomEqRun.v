(** Continue from the successful intern_nstr return on the current machine.
    This writes a local handle, checks that it fits, recomputes the cursor,
    and returns to rom_names_to. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64Ownership X64CompilerBin X64CheckAPinStart X64PresizeFrame
  X64RomNamesHead X64RomNamesBytes X64RomNameHead X64RomNameBytes
  X64RomBlock X64RomBlockOps X64RomStringCallBytes X64RomStringCallRun
  X64NanonResumeNumeric X64NanonPushReturn X64RomChildReturn
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  X64RomEqFrame X64RomEqBytes AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64Ownership X64CompilerBin X64CheckAPinStart X64PresizeFrame
  X64RomNamesHead X64RomNamesBytes X64RomNameHead X64RomNameBytes
  X64RomBlock X64RomBlockOps X64RomStringCallBytes X64RomStringCallRun
  X64NanonResumeNumeric X64NanonPushReturn X64RomChildReturn
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  X64RomEqFrame X64RomEqBytes AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomEqRun.
Local Opaque load X64.store.

Definition spilled d := pinWrite d 16 (W 67108864).
Definition compared d := cmpAcc (setReg d RAX (W 4294967296)) (W 67108864).
Definition cursor10 d := setReg (setFlags (setReg (compared d) RDI (W 2))
  (addFlags (W 8) (W 2) (W 10))) RDI (W 10).
Definition cursor12 d := setReg (setFlags (cursor10 d)
  (addFlags (W 2) (W 10) (W 12))) RDI (W 12).
Definition restored d := pop (release112 (setReg (cursor12 (spilled d)) RAX (W 67108864))).
Definition returned b d := State (restored d) (afterRomNameCall b).

Lemma spill_eq b G m d :
  LayoutOk G -> FrameBounds G d 14 -> MemRel G m (dmem d) ->
  LayoutApart (checkerImage b) G -> LoadedImage (checkerImage b) (dmem d) ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 16) = Some old) /\
  MemRel G m (dmem (spilled d)) /\
  LoadedImage (checkerImage b) (dmem (spilled d)) /\
  Pres G (frameTop d 14) (dmem d) (dmem (spilled d)).
Proof.
  intros Layout Bounds M Apart Loaded.
  assert (Region : StackAddresses G (region (offset (regs d RSP) 16) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 14 (16+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 14 (16+j) Bounds ltac:(lia)). }
  split.
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) 16) j)).
    apply (mem_stack M). apply Region. exists j. split; [exact J|reflexivity].
  - split.
    + unfold spilled, pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) 16) 8);
        [exact Layout|exact M|exact Region|apply frame_store|apply store_ownership].
    + split.
      * intros q val Cell. unfold spilled. rewrite pin_write_outside; [exact (Loaded q val Cell)|].
        intro Hit. pose proof (Apart _ (or_intror (or_introl (Region q Hit)))) as Absent.
        rewrite address_coordinate, Cell in Absent. discriminate.
      * unfold spilled, pinWrite.
        eapply pres_of_memory_frame with (d:=d)
          (u:=setMem d (store 8 (dmem d) (offset (regs d RSP) 16) (U (W 67108864))))
          (B:=region (offset (regs d RSP) 16) 8).
        -- apply store_ownership.
        -- apply frame_store.
        -- intros q [j [J Eq]]. subst q. unfold WritableAddress, Writable. left.
           rewrite offset_add, (@frame_offset_coordinate G d 14 (16+j) Layout Bounds ltac:(lia)).
           unfold FrameBounds, frameTop in *. lia.
Qed.

Lemma eleven_steps b d :
  BlockImage resultBlock b (dmem d) -> regs d RAX = W 67108864 ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 16) = Some old) ->
  let x := spilled d in
  BlockImage resultBlock b (dmem x) -> BlockImage releaseBlock b (dmem x) ->
  NameSlot x 3 (W 2) -> NameSlot x 4 (W 2) -> NameSlot x 14 (afterRomNameCall b) ->
  resume 11 (fun s => s = returned b d) (State d (returnPC b)).
Proof.
  intros Entry Value Owned x Code Tail Cursor Size Ret.
  assert (Result : NameSlot x 2 (W 67108864)) by exact (name_slot_store d 2 (W 67108864)).
  eapply (set_slot d (W 67108864) (op_806 b) Entry Value Owned).
  eapply (block_step x (op_811 b) Code).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (cmp_slot (setReg x RAX (W 4294967296)) (W 67108864) (op_821 b) Code Result).
  eapply (fall (compared x) (op_826 b) Code eq_refl).
  eapply (get_slot (compared x) (W 2) (op_832 b) Code Cursor).
  eapply (block_step (setReg (compared x) RDI (W 2)) (op_837 b) Code).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (block_step (cursor10 x) (op_841 b) Code).
  cbn [interp]. rewrite memory_operand. apply readMem_wp. exists (U (W 2)).
  split; [rewrite local_address; exact Size|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (get_slot (cursor12 x) (W 67108864) (op_846 b) Code Result).
  pose (z := setReg (cursor12 x) RAX (W 67108864)).
  eapply (block_step z (op_851 b) Code). cbn [interp All].
  eapply (block_step z (op_948 b) Tail).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (block_step (release112 z) (op_952 b) Tail).
  cbn [interp]. apply readMem_wp. exists (U (afterRomNameCall b)).
  split; [rewrite release112_sp; exact Ret|]. rewrite W_U. reflexivity.
Qed.

Lemma restored_stack G d :
  LayoutOk G -> FrameBounds G d 14 -> U (regs (restored d) RSP) = U (regs d RSP) + 120.
Proof.
  intros Layout Bounds.
  change (U (add (add (W 112) (regs d RSP)) (W 8)) = U (regs d RSP) + 120).
  rewrite !add_unsigned. change (U (W 112)) with 112. change (U (W 8)) with 8.
  pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
  unfold FrameBounds, frameTop in Bounds.
  rewrite (Z.mod_small (112 + U (regs d RSP))) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** In the machine at the callee entry the added return word makes
    fifteen slots below rom_name's saved return address. *)
Lemma caller_post G v d :
  LayoutOk G -> FrameBounds G d 14 -> TPost G 0 v d ->
  Pres G (frameTop d 14) (dmem d) (dmem (spilled d)) ->
  TPost G 15 v (restored d).
Proof.
  intros Layout Bounds Call Store.
  pose proof (tp_stack Call) as Top.
  assert (Same : frameTop d 14 = frameTop v 15) by (unfold frameTop in *; lia).
  constructor.
  - rewrite (restored_stack G d Layout Bounds), <- Same. unfold frameTop.
    pose proof (U_range (regs d RSP)). lia.
  - exact (tp_caller Call).
  - exact (tp_table Call).
  - exact (tp_fuel Call).
  - rewrite <- Same. eapply pres_trans; [|exact Store].
    eapply pres_mono; [exact (tp_memory Call)|]. unfold frameTop in *. lia.
Qed.

Record RomEqResult b G m v u : Prop := {
  eq_pc : pc u = afterRomNameCall b;
  eq_handle : regs (machine u) RAX = W 67108864;
  eq_cursor : regs (machine u) RDI = W 12;
  eq_table : U (regs (machine u) R15) = Z.of_nat (tableAddress G);
  eq_fuel : U (regs (machine u) R14) <= 4611686018427366515;
  eq_space : U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741664;
  eq_post : TPost G 15 (machine v) (machine u);
  eq_mem : MemRel G m (dmem (machine u));
  eq_loaded : LoadedImage (checkerImage b) (dmem (machine u))
}.

Theorem return_to_names b G input pins origin v final m :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  StringEntryResult b G input pins origin v ->
  LoadedImage (checkerImage b) (dmem (machine final)) ->
  pc final = returnPC b -> TPost G 0 (machine v) (machine final) ->
  MemRel G m (dmem (machine final)) -> regs (machine final) RAX = W 67108864 ->
  forall bits, exists out rest, drive numericExecute 11 final bits = Some (out,rest) /\
    RomEqResult b G m v out.
Proof.
  intros Layout Apart Low High Entry Loaded PC Post M Value bits.
  pose proof (caller_slots b G input pins origin v (machine final) Layout Entry Post)
    as [Bounds Space Table Fuel Cursor Size Ret].
  destruct (spill_eq b G m (machine final) Layout Bounds M Apart Loaded)
    as [Owned [Memory [Present Store]]].
  destruct (result_images b _ Low High Present) as [Code Tail].
  pose proof (eleven_steps b (machine final) (proj1 (result_images b _ Low High Loaded))
    Value Owned Code Tail
    (reader_slot_other _ 2 3 (W 67108864) _ ltac:(lia) ltac:(lia) ltac:(lia) Cursor)
    (reader_slot_other _ 2 4 (W 67108864) _ ltac:(lia) ltac:(lia) ltac:(lia) Size)
    (reader_slot_other _ 2 14 (W 67108864) _ ltac:(lia) ltac:(lia) ltac:(lia) Ret)) as Steps.
  assert (Run : resume 11 (fun u => u = returned b (machine final)) final).
  { rewrite <- PC in Steps. destruct final. exact Steps. }
  destruct (runs _ _ _ Run bits) as [out [rest [Exec Eq]]].
  change (out = returned b (machine final)) in Eq. subst out.
  exists (returned b (machine final)),rest. split; [exact Exec|].
  constructor; cbn [returned machine pc].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Table.
  - exact Fuel.
  - rewrite (restored_stack G (machine final) Layout Bounds). lia.
  - exact (caller_post G _ _ Layout Bounds Post Store).
  - exact Memory.
  - exact Present.
Qed.

End X64RomEqRun.
Print Assumptions X64RomEqRun.eleven_steps X64RomEqRun.caller_post X64RomEqRun.return_to_names.
