(** Execute the outer reader's actual return-value spills and both unsigned
    bounds guards. The pin length is re-read at R15+1488 from the heap
    after the four interner writes and the three local stores. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CheckAPinStart X64RomNamesBytes X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomNameDispatch X64RomChildReturn X64RomParentBytes X64RomParentFrame
  X64NanonResumeNumeric X64NumericExecution X64ExecutionBound
  AguaL AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLAbiInitialHeap AguaLCheckLoadedPresize AguaLCheckLoadedNanonPush
  AguaLCheckLoadedReader AguaLCheckLoadedPins AguaCheckerInlinedData AguaCheckerTable.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CheckAPinStart X64RomNamesBytes X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomNameDispatch X64RomChildReturn X64RomParentBytes X64RomParentFrame
  X64NanonResumeNumeric X64NumericExecution X64ExecutionBound
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLAbiInitialHeap AguaLCheckLoadedPresize AguaLCheckLoadedNanonPush
  AguaLCheckLoadedReader.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomParentSteps.

Local Opaque load checkerTable presized AguaCheckerInlinedData0001.

Local Lemma bytes_set64 m a i v n :
  AguaL.bytes (AguaL.set64 m a i v) n = AguaL.bytes m n.
Proof. reflexivity. Qed.

Lemma pushed_bytes input pins :
  AguaL.bytes (nanonPushed input pins) pinsArray = pins.
Proof.
  unfold nanonPushed, pinsArray. rewrite !bytes_set64.
  exact (presized_pins input pins).
Qed.

Local Opaque nanonPushed.

Lemma parent_length b G input pins extra origin d :
  LayoutOk G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra -> ParentFrame b G input pins origin d ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U (address (List.length pins))) /\
  10 <= U (address (List.length pins)).
Proof.
  intros Layout Table Match Frame.
  destruct (reader_length G (nanonPushed input pins) d Layout Table
    (pf_memory _ _ _ _ _ _ Frame) (pf_table _ _ _ _ _ _ Frame)) as [Read Size].
  rewrite pushed_bytes in Read, Size. split; [exact Read|].
  rewrite Size, Match, List.length_app, Nat2Z.inj_add,
    AguaLCheckLoadedPins.pin_rom_size. lia.
Qed.

Lemma at_most_length length :
  10 <= U length -> test CA (subFlags (W 10) length (sub (W 10) length)) = false.
Proof.
  intro Bound. cbn [test]. rewrite sub_carry_unsigned, sub_zero_equal.
  change (U (W 10)) with 10.
  destruct (10 <? U length) eqn:C; [reflexivity|].
  apply Z.ltb_ge in C. rewrite (proj2 (Z.eqb_eq 10 (U length)) ltac:(lia)). reflexivity.
Qed.

Lemma parent_sp48 d : addr d (slot RSP 48) = offset (regs d RSP) 48.
Proof. exact (pin_sp_address d 48). Qed.

Definition savedHandle d := pinWrite d 16 (W 0).
Definition savedCursor d := pinWrite (savedHandle d) 24 (W 2).
Definition savedIndex d := pinWrite (setReg (savedCursor d) RAX (W 2)) 48 (W 2).
Definition plusEight d :=
  setReg (setFlags (setReg d RAX (W 2)) (addFlags (W 8) (W 2) (W 10))) RAX (W 10).
Definition compared d limit :=
  setFlags (plusEight d) (subFlags (W 10) limit (sub (W 10) limit)).
Definition checked d limit := compared (compared (savedIndex d) limit) (W 2).
Definition parentState b d limit := State (checked d limit) (romNameOffset b 209).

Local Lemma resume_done (Q : X64.state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque resume.
Local Lemma reload b n (Q : X64.state -> Prop) d i a :
  ParentRow b i 5 (W 0) (Mov64 (Reg RAX) (RM (Mem a))) ->
  ParentImage b (dmem d) ->
  load 8 (dmem d) (addr d a) = Some (U (W 2)) ->
  resume n Q (State (setReg d RAX (W 2)) (romNameOffset b (i+5))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Code Read Next. refine (parent_step b n Q d _ _ _ _ Row Code _).
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 2)).
  split; [exact Read|]. rewrite W_U, writeReg64. exact Next.
Qed.

Local Lemma spill b n (Q : X64.state -> Prop) d :
  ParentImage b (dmem d) ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 48) = Some old) ->
  resume n Q (State (pinWrite (setReg d RAX (W 2)) 48 (W 2)) (romNameOffset b 168)) ->
  resume (Datatypes.S n) Q (State (setReg d RAX (W 2)) (romNameOffset b 163)).
Proof.
  intros Code Own Next.
  refine (parent_step b n Q (setReg d RAX (W 2)) _ _ _ _ (op_163 b) Code _).
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite parent_sp48.
  apply writeMem_wp. split;[exact Own|exact Next].
Qed.

Local Lemma plus b n (Q : X64.state -> Prop) d i :
  ParentRow b i 4 (W 0) (Bin Add (Reg RAX) (Imm 8)) ->
  ParentImage b (dmem d) ->
  resume n Q (State (plusEight d) (romNameOffset b (i+4))) ->
  resume (Datatypes.S n) Q (State (setReg d RAX (W 2)) (romNameOffset b i)).
Proof.
  intros Row Code Next. refine (parent_step b n Q (setReg d RAX (W 2)) _ _ _ _ Row Code _).
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Local Lemma compare_read b n (Q : X64.state -> Prop) d i width a limit :
  ParentRow b i width (W 0) (Cmp (Reg RAX) (RM (Mem a))) ->
  ParentImage b (dmem d) ->
  load 8 (dmem d) (addr (plusEight d) a) = Some (U limit) ->
  resume n Q (State (compared d limit) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State (plusEight d) (romNameOffset b i)).
Proof.
  intros Row Code Read Next. refine (parent_step b n Q (plusEight d) _ _ _ _ Row Code _).
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U limit). split;[exact Read|]. rewrite W_U. exact Next.
Qed.


Local Lemma length_read d limit :
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U limit) ->
  load 8 (dmem d) (addr (plusEight d) (slot R15 1488)) = Some (U limit).
Proof. exact (fun H => H). Qed.

Local Lemma length_guard b n (Q : X64.state -> Prop) d limit :
  ParentImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U limit) ->
  10 <= U limit ->
  resume n Q (State (compared d limit) (romNameOffset b 186)) ->
  resume (Datatypes.S (Datatypes.S n)) Q (State (plusEight d) (romNameOffset b 177)).
Proof.
  intros Code Read Fit Next.
  refine (compare_read b (Datatypes.S n) Q d 177 7 (slot R15 1488) limit
    (op_177 b) Code (length_read d limit Read) _).
  refine (parent_step b n Q (compared d limit) _ _ _ _ (op_184 b) Code _).
  cbn [interp].
  assert (Fall : test CA (status (compared d limit)) = false) by exact (at_most_length limit Fit).
  rewrite Fall. exact Next.
Qed.

Local Lemma cursor_guard b (Q : X64.state -> Prop) d :
  ParentImage b (dmem d) -> NameSlot d 6 (W 2) ->
  Q (State (compared d (W 2)) (romNameOffset b 209)) ->
  resume 2 Q (State (plusEight d) (romNameOffset b 195)).
Proof.
  intros Code Slot Next.
  refine (compare_read b 1%nat Q d 195 5 (slot RSP 48) (W 2) (op_195 b) Code _ _).
  { rewrite parent_sp48. exact Slot. }
  refine (parent_step b 0%nat Q (compared d (W 2)) _ _ _ _ (op_200 b) Code _).
  cbn [interp]. change (test CAE (status (compared d (W 2)))) with true.
  cbn [All]. apply resume_done. exact Next.
Qed.

Local Lemma final_four b (Q : X64.state -> Prop) d :
  ParentImage b (dmem d) -> NameSlot d 6 (W 2) ->
  Q (State (compared d (W 2)) (romNameOffset b 209)) ->
  resume 4 Q (State d (romNameOffset b 186)).
Proof.
  intros Code Slot Next.
  refine (reload b 3%nat Q d 186 (slot RSP 48) (op_186 b) Code _ _).
  { rewrite parent_sp48. exact Slot. }
  refine (plus b 2%nat Q d 191 (op_191 b) Code _).
  exact (cursor_guard b Q d Code Slot Next).
Qed.

Local Lemma final_six b (Q : X64.state -> Prop) d limit :
  ParentImage b (dmem d) -> NameSlot d 6 (W 2) ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U limit) ->
  10 <= U limit ->
  Q (State (compared (compared d limit) (W 2)) (romNameOffset b 209)) ->
  resume 6 Q (State (plusEight d) (romNameOffset b 177)).
Proof.
  intros Code Slot Read Fit Next.
  refine (length_guard b 4%nat Q d limit Code Read Fit _).
  exact (final_four b Q (compared d limit) Code Slot Next).
Qed.

Lemma twelve_steps b d limit :
  ParentImage b (dmem d) -> regs d RAX = W 0 -> regs d RDI = W 2 ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 16) = Some old) ->
  let x := savedHandle d in
  ParentImage b (dmem x) ->
  (exists old, load 8 (dmem x) (offset (regs x RSP) 24) = Some old) ->
  let y := savedCursor d in
  ParentImage b (dmem y) -> NameSlot y 3 (W 2) ->
  (exists old, load 8 (dmem y) (offset (regs y RSP) 48) = Some old) ->
  let z := savedIndex d in
  ParentImage b (dmem z) -> NameSlot z 6 (W 2) ->
  load 8 (dmem z) (addr z (slot R15 1488)) = Some (U limit) -> 10 <= U limit ->
  resume 12 (fun s => s = parentState b d limit) (State d (afterParentCall b)).
Proof.
  intros Image Zero Two Own16 x X Own24 y Y Cursor Own48 z Z Index Length Fit.
  refine (parent_step b 11%nat (fun s => s = parentState b d limit) d _ _ _ _ (op_148 b) Image _).
  cbn [interp readOp]. rewrite readReg64, Zero. cbn [writeRM]. rewrite pin_sp16.
  apply writeMem_wp. split; [exact Own16|].
  refine (parent_step b 10%nat (fun s => s = parentState b d limit) x _ _ _ _ (op_153 b) X _).
  cbn [interp readOp]. rewrite readReg64. change (regs x RDI) with (regs d RDI).
  rewrite Two. cbn [writeRM]. rewrite name_sp24.
  apply writeMem_wp. split; [exact Own24|].
  refine (reload b 9%nat _ y 158 (slot RSP 24) (op_158 b) Y _ _).
  { rewrite name_sp24. exact Cursor. }
  refine (spill b 8%nat _ y Y Own48 _).
  refine (reload b 7%nat _ z 168 (slot RSP 48) (op_168 b) Z _ _).
  { rewrite parent_sp48. exact Index. }
  refine (plus b 6%nat _ z 173 (op_173 b) Z _).
  refine (final_six b _ z limit Z Index Length Fit _).
  exact (eq_refl (parentState b d limit)).
Qed.

Local Transparent resume.
Lemma compared_frame b G input pins origin d limit :
  ParentFrame b G input pins origin d ->
  ParentFrame b G input pins origin (compared d limit).
Proof.
  intro Frame. unfold compared, plusEight.
  apply parent_flags, parent_rax, parent_flags, parent_rax. exact Frame.
Qed.

Record ParentResult b G input pins origin v : Prop := {
  pr_pc : pc v = romNameOffset b 209;
  pr_frame : ParentFrame b G input pins origin (machine v);
  pr_handle : NameSlot (machine v) 2 (W 0);
  pr_cursor : NameSlot (machine v) 3 (W 2);
  pr_index : NameSlot (machine v) 6 (W 2);
  pr_end : regs (machine v) RAX = W 10;
  pr_next : regs (machine v) RDI = W 2;
  pr_length : 10 <= U (address (List.length pins))
}.

Local Lemma moved_slot d i v : NameSlot d i v -> NameSlot (setReg d RAX (W 2)) i v.
Proof. exact (fun H => H). Qed.
Local Lemma same_slot d i v limit : NameSlot d i v -> NameSlot (compared d limit) i v.
Proof. exact (fun H => H). Qed.
Local Lemma saved_handle d : NameSlot (savedIndex d) 2 (W 0).
Proof.
  apply (reader_slot_other (setReg (savedCursor d) RAX (W 2)) 6 2
    (W 2) (W 0) ltac:(lia) ltac:(lia) ltac:(lia)).
  apply moved_slot.
  apply (reader_slot_other (savedHandle d) 3 2 (W 2) (W 0) ltac:(lia) ltac:(lia) ltac:(lia)).
  exact (name_slot_store d 2 (W 0)).
Qed.

Local Lemma compared_slot d limit i v :
  NameSlot d i v -> NameSlot (compared (compared d limit) (W 2)) i v.
Proof. intro H. exact (same_slot _ i v (W 2) (same_slot d i v limit H)). Qed.

Local Opaque X64.store.

Lemma resume_at_pc n Q s p :
  pc s = p -> resume n Q (State (machine s) p) -> resume n Q s.
Proof. destruct s. intros E. subst p. exact (fun H => H). Qed.

Local Lemma moved_owned d :
  (exists old, load 8 (dmem (setReg d RAX (W 2)))
    (offset (regs (setReg d RAX (W 2)) RSP) 48) = Some old) ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 48) = Some old).
Proof. exact (fun H => H). Qed.

Local Lemma off_stack_chain z y x d limit q :
  dmem z q = dmem (setReg y RAX (W 2)) q ->
  dmem y q = dmem x q -> dmem x q = dmem d q ->
  dmem (compared (compared z limit) (W 2)) q = dmem d q.
Proof.
  intros Z Y X. change (dmem z q = dmem y q) in Z.
  exact (eq_trans Z (eq_trans Y X)).
Qed.

Theorem check_parent b G input pins extra origin r u :
  LayoutOk G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra -> ParentOffStack b G ->
  FrameBounds G (machine u) 14 ->
  AtTagCall b G (presized input pins) (W 0) (afterRomNameCall b) (B 1) origin r ->
  ChildResult b G input pins r u -> ParentImage b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 12 u bits = Some (v,rest) /\
    ParentResult b G input pins origin v /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine v) q = dmem (machine u) q).
Proof.
  intros Layout Table Match Apart Bounds Call Result Image bits.
  pose (d := machine u).
  pose (x := savedHandle d). pose (y := savedCursor d).
  pose (a := setReg y RAX (W 2)). pose (z := savedIndex d).
  pose (limit := address (List.length pins)).
  pose proof (recover_parent b G input pins origin r u Layout Table Bounds Call Result Image) as F.
  destruct (parent_store b G input pins origin d 2 (W 0) Layout Apart F ltac:(lia))
    as [Own16 [X Same16]].
  destruct (parent_store b G input pins origin x 3 (W 2) Layout Apart X ltac:(lia))
    as [Own24 [Y Same24]].
  pose proof (parent_rax b G input pins origin y (W 2) Y) as A.
  destruct (parent_store b G input pins origin a 6 (W 2) Layout Apart A ltac:(lia))
    as [Own48 [Z Same48]].
  pose proof (saved_handle d) as Handle.
  assert (Cursor : NameSlot y 3 (W 2)) by exact (name_slot_store x 3 (W 2)).
  assert (Index : NameSlot z 6 (W 2)) by exact (name_slot_store a 6 (W 2)).
  destruct (parent_length b G input pins extra origin z Layout Table Match Z) as [Length Fit].
  pose proof (twelve_steps b d limit Image (cr_handle _ _ _ _ _ _ Result)
    (cr_cursor _ _ _ _ _ _ Result) Own16 (pf_image _ _ _ _ _ _ X) Own24
    (pf_image _ _ _ _ _ _ Y) Cursor (moved_owned y Own48) (pf_image _ _ _ _ _ _ Z) Index Length Fit) as Steps.
  assert (Run : resume 12 (fun v => v = parentState b d limit) u).
  { exact (resume_at_pc _ _ _ _ (cr_pc _ _ _ _ _ _ Result) Steps). }
  destruct (runs _ _ _ Run bits) as [v [rest [Exec Eq]]].
  change (v = parentState b d limit) in Eq. subst v.
  exists (parentState b d limit),rest. split; [exact Exec|]. split.
  - constructor.
    + reflexivity.
    + exact (compared_frame b G input pins origin _ (W 2)
        (compared_frame b G input pins origin z limit Z)).
    + exact (compared_slot z limit 2 _ Handle).
    + apply (compared_slot z limit 3 (W 2)).
      exact (reader_slot_other a 6 3 (W 2) (W 2) ltac:(lia) ltac:(lia) ltac:(lia)
        (moved_slot _ _ _ Cursor)).
    + exact (compared_slot z limit 6 _ Index).
    + reflexivity.
    + exact (cr_cursor _ _ _ _ _ _ Result).
    + exact Fit.
  - intros q Off. exact (off_stack_chain z y x d limit q
      (Same48 q Off) (Same24 q Off) (Same16 q Off)).
Qed.

End X64RomParentSteps.
