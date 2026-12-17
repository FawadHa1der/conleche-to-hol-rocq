(** Concrete x64 stack check at the first intern_nstr call. Use the
    incoming heap's checked descriptor, pass the 408-byte threshold,
    then reserve the callee's own 16 words. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs
  X64CodeOverlay X64InternalImage X64SetupStoreBytes X64RomNamesHead
  X64RomNameBytes X64RomCommitSource X64RomStringCallBytes X64RomStringCallRun
  X64InternalNstr X64NumericExecution X64ExecutionBound X64NumericPrefix
  X64NstrGuardBytes X64NstrGuardImage
  AguaLCompilerLeaf AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLStatementPost AguaLStackOwnership AguaLStackFrames.
Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CodeOverlay
  X64InternalImage X64SetupStoreBytes X64RomNamesHead X64RomNameBytes
  X64RomCommitSource X64RomStringCallBytes X64RomStringCallRun X64InternalNstr
  X64NumericExecution X64ExecutionBound X64NumericPrefix X64NstrGuardBytes
  X64NstrGuardImage AguaLCompilerLeaf AguaLHeapView AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame
  AguaLPhysicalCallPush AguaLStatementPost AguaLStackOwnership AguaLStackFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NstrGuard.
Local Opaque advancedHeap load checkerImage.

Definition EntryStop b s :=
  pc s = returnPC b \/ pc s = W (b + 1763547) \/
  pc s = W (b + 1763554) \/ pc s = W (b + 1763538).

Lemma exit_stops b G input pins v final :
  NstrExit b G input pins v final -> EntryStop b final.
Proof.
  intro Exit. destruct (nstr_exit_cases b G input pins v final Exit)
    as [[PC _]|[_ [[PC _]|[[PC _]|PC]]]].
  - left. exact PC.
  - right. left. exact PC.
  - right. right. left. exact PC.
  - right. right. right. exact PC.
Qed.

Definition atNstr b d i := State d (offset (nstrPC b) i).
Lemma inside_nstr b d i : 0 <= b -> 2633170 + b < wordModulus ->
  (i < 655)%nat -> ~ EntryStop b (atNstr b d i).
Proof.
  intros Low High I.
  assert (Here : U (pc (atNstr b d i)) = b + 2123443 + Z.of_nat i).
  { unfold atNstr. cbn [pc]. rewrite nstr_offset, U_W. apply Z.mod_small. lia. }
  intros [Hit | [Hit | [Hit | Hit]]]; rewrite Hit in Here.
  - rewrite (string_return b ltac:(unfold RomNameFits; lia)) in Here. lia.
  - rewrite U_W, Z.mod_small in Here by lia. lia.
  - rewrite U_W, Z.mod_small in Here by lia. lia.
  - rewrite U_W, Z.mod_small in Here by lia. lia.
Qed.

Definition copied d := setReg d RAX (regs d RSP).
Definition distance d limit :=
  let x := regs d RSP in
  setReg (setFlags (copied d) (subFlags x limit (sub x limit))) RAX (sub x limit).
Definition tested d limit :=
  let x := sub (regs d RSP) limit in
  setFlags (distance d limit) (subFlags x (W 408) (sub x (W 408))).
Definition reserved d limit :=
  let x := regs d RSP in
  setReg (setFlags (tested d limit) (subFlags x (W 128) (sub x (W 128))))
    RSP (sub x (W 128)).
Definition afterGuard b G s :=
  atNstr b (reserved (machine s) (address (stackLow G))) 26.

Lemma guard_falls d limit :
  U (regs d RSP) - U limit = 1073741536 ->
  test CB (status (tested d limit)) = false.
Proof.
  intro Room. unfold tested. cbn [setFlags status]. rewrite cmp_unsigned_below.
  rewrite sub_unsigned, Room. reflexivity.
Qed.

Lemma guard_path b d limit :
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (nstrPC b) guardBytes ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U (regs d RSP) - U limit = 1073741536 ->
  Prefix (EntryStop b) 5 (atNstr b d 0) (atNstr b (reserved d limit) 26).
Proof.
  intros Low High Image Read Space.
  eapply (prefix_cons (EntryStop b) _ _ (atNstr b (copied d) 3)).
  - exact (inside_nstr b _ 0 Low High ltac:(lia)).
  - eapply (tick_row d _ (op_0 b) Image). cbn [interp readOp].
    rewrite readReg64, writeReg64. reflexivity.
  - eapply (prefix_cons (EntryStop b) _ _ (atNstr b (distance d limit) 7)).
    + exact (inside_nstr b _ 3 Low High ltac:(lia)).
    + eapply (tick_row (copied d) _ (op_3 b) Image).
      cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
      split; [exact Read|]. rewrite W_U, readReg64, writeReg64. reflexivity.
    + eapply (prefix_cons (EntryStop b) _ _ (atNstr b (tested d limit) 13)).
      * exact (inside_nstr b _ 7 Low High ltac:(lia)).
      * eapply (tick_row (distance d limit) _ (op_7 b) Image).
        cbn [interp]. rewrite readReg64. reflexivity.
      * eapply (prefix_cons (EntryStop b) _ _ (atNstr b (tested d limit) 19)).
        -- exact (inside_nstr b _ 13 Low High ltac:(lia)).
        -- eapply (tick_row (tested d limit) _ (op_13 b) Image).
           cbn [interp]. rewrite (guard_falls d limit Space). reflexivity.
        -- eapply (prefix_cons (EntryStop b) _ _ (atNstr b (reserved d limit) 26)).
           ++ exact (inside_nstr b _ 19 Low High ltac:(lia)).
           ++ eapply (tick_row (tested d limit) _ (op_19 b) Image).
              cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity.
           ++ apply prefix_done.
Qed.

Record GuardResult b G input pins v s : Prop := {
  ng_pc : pc s = offset (nstrPC b) 26;
  ng_mem : MemRel G (advancedHeap input pins) (dmem (machine s));
  ng_bounds : FrameBounds G (machine s) 16;
  ng_room : CallRoom G (machine s);
  ng_space : U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741408;
  ng_sp : regs (machine s) RSP = sub (regs (machine v) RSP) (W 128);
  ng_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  ng_fuel : U (regs (machine s) R14) = 4611686018427366515;
  ng_arg0 : regs (machine s) RDI = W 0;
  ng_arg1 : regs (machine s) R8 = W 0;
  ng_arg2 : regs (machine s) R9 = W 2;
  ng_ret : NameSlot (machine s) 16 (returnPC b);
  ng_memory : dmem (machine s) = dmem (machine v);
  ng_caller : regs (machine s) RBP = regs (machine v) RBP;
  ng_vec : zmms (machine s) = zmms (machine v);
  ng_loaded : LoadedImage (checkerImage b) (dmem (machine s))
}.

Theorem concrete_guard b G input pins origin v :
  0 <= b -> 2633170 + b < wordModulus ->
  LoadedImage (checkerImage b) (dmem (machine v)) ->
  StringEntryResult b G input pins origin v ->
  Prefix (EntryStop b) 5 v (afterGuard b G v) /\
  GuardResult b G input pins v (afterGuard b G v).
Proof.
  intros Low High Loaded [PC _ M Bounds Space Table Fuel Arg0 Arg1 Arg2 Ret].
  destruct v as [d p]. cbn [pc] in PC. subst p.
  cbn [machine] in Loaded,M,Bounds,Space,Table,Fuel,Arg0,Arg1,Arg2,Ret.
  pose (limit := address (stackLow G)).
  assert (Limit : U limit = Z.of_nat (stackLow G)).
  { apply address_value. pose proof (U_range (regs d RSP)). lia. }
  assert (Read : load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit)).
  { change (load 8 (dmem d) (descriptor d 8) = Some (U limit)).
    rewrite (@descriptor_table_cell G d 8 Table). exact (mem_limit M). }
  assert (SP : U (regs (reserved d limit) RSP) = U (regs d RSP) - 128).
  { change (U (sub (regs d RSP) (W 128)) = U (regs d RSP) - 128).
    apply subtract_small. lia. }
  split.
  - pose proof (guard_path b d limit Low High (loaded_guard b _ Low High Loaded)
      Read ltac:(lia)) as Run.
    unfold atNstr in Run. rewrite offset_zero in Run. exact Run.
  - change (GuardResult b G input pins (State d (nstrPC b)) (atNstr b (reserved d limit) 26)).
    constructor; cbn [atNstr machine pc].
    + reflexivity.
    + exact M.
    + unfold FrameBounds, frameTop in Bounds |- *. rewrite SP. lia.
    + unfold CallRoom. rewrite SP. lia.
    + rewrite SP. lia.
    + reflexivity.
    + exact Table.
    + exact Fuel.
    + exact Arg0.
    + exact Arg1.
    + exact Arg2.
    + change (load 8 (dmem d) (add (sub (regs d RSP) (W 128)) (W 128)) =
        Some (U (returnPC b))).
      rewrite sub_add_restore. exact Ret.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact Loaded.
Qed.

Corollary guard_execution b G input pins origin v :
  0 <= b -> 2633170 + b < wordModulus ->
  LoadedImage (checkerImage b) (dmem (machine v)) ->
  StringEntryResult b G input pins origin v ->
  forall bits, exists rest,
    drive numericExecute 5 v bits = Some (afterGuard b G v,rest) /\
    GuardResult b G input pins v (afterGuard b G v).
Proof.
  intros Low High Loaded Entry bits.
  destruct (concrete_guard b G input pins origin v Low High Loaded Entry) as [Path Result].
  destruct (run_prefix _ _ _ _ Path bits) as [rest Run].
  exists rest. exact (conj Run Result).
Qed.
End X64NstrGuard.
Print Assumptions X64NstrGuard.concrete_guard.
Print Assumptions X64NstrGuard.guard_execution.
