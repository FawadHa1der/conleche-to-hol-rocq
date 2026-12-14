(** The two paths out of the test at ca_f_rom_names_to+41. An empty
    traversal returns its cursor. A positive traversal calls the actual
    reader, except that a zero counter branches to ca_exhausted first.
    Slot numbers at reader entry include the newly pushed return word. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64FullFrame X64CompilerBin X64CallHoare X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesBytes X64RomNamesHead AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame
  AguaLStackFrames AguaLStackOwnership AguaLPhysicalCallPush.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  X64CompilerBin X64CallHoare X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesBytes X64RomNamesHead AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame
  AguaLStackFrames AguaLStackOwnership AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomNamesDispatch.
Local Opaque load.

Definition namesRelease d :=
  let sp := regs d RSP in
  setReg (setFlags d (addFlags (W 40) sp (add (W 40) sp))) RSP (add (W 40) sp).
Definition namesPop d := setReg d RSP (add (regs d RSP) (W 8)).

Record NamesReturned b G m cursor ret origin s : Prop := {
  nr_pc : pc s = ret;
  nr_result : regs (machine s) RAX = cursor;
  nr_memory : MemRel G m (dmem (machine s));
  nr_sp : regs (machine s) RSP = add (regs origin RSP) (W 8);
  nr_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  nr_fuel : regs (machine s) R14 = regs origin R14;
  nr_vec : zmms (machine s) = zmms origin;
  nr_keep : NamesKept G origin (machine s);
  nr_image : RomNamesImage b (dmem (machine s))
}.

Lemma names_release_sp d :
  regs (namesRelease d) RSP = offset (regs d RSP) 40.
Proof.
  change (add (W 40) (regs d RSP) = offset (regs d RSP) 40).
  rewrite add_comm. reflexivity.
Qed.

Lemma names_empty_post b G m origin d cursor ret :
  NameFrame b G m origin d ->
  NamesReturned b G m cursor ret origin
    (State (namesPop (namesRelease (setReg d RAX cursor))) ret).
Proof.
  intros [Memory Bounds Room Space SP Table Fuel Vec Keep Image].
  constructor; cbn [pc machine].
  - reflexivity.
  - reflexivity.
  - exact Memory.
  - change (add (add (W 40) (regs d RSP)) (W 8) = add (regs origin RSP) (W 8)).
    rewrite SP, (add_comm (W 40)), sub_add_restore. reflexivity.
  - exact Table.
  - exact Fuel.
  - exact Vec.
  - exact Keep.
  - exact Image.
Qed.

Lemma rom_names_empty b G m origin d cursor ret :
  NameFrame b G m origin d -> NameSlot d 0 cursor -> NameSlot d 5 ret ->
  romNamesRun b 4 (NamesReturned b G m cursor ret origin)
    (State d (romNamesOffset b 43)).
Proof.
  intros Frame Start RetWord.
  pose proof (nf_image _ _ _ _ _ Frame) as Image.
  eapply (rom_names_step b _ _ d _ _ _ (rom_names_op_43 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U cursor).
  split; [rewrite name_sp0; exact Start|]. rewrite W_U, writeReg64. cbn [All].
  pose (out := setReg d RAX cursor).
  eapply (rom_names_step b _ _ out _ _ _ (rom_names_op_47 b)); [exact Image|].
  change (romNamesRun b 2 (NamesReturned b G m cursor ret origin)
    (State out (romNamesOffset b 161))).
  eapply (rom_names_step b _ _ out _ _ _ (rom_names_op_161 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (rom_names_step b _ _ (namesRelease out) _ _ _ (rom_names_op_165 b));
    [exact Image|].
  cbn [interp]. apply readMem_wp. exists (U ret).
  split; [rewrite names_release_sp; exact RetWord|].
  rewrite W_U. exact (names_empty_post b G m origin d cursor ret Frame).
Qed.

(** A real CALL adds one word below the five locals. Offsets from the
    pushed RSP recover each old slot with one added to its index. *)
Lemma name_call_slot d next i v :
  (i <= 5)%nat -> NameSlot d i v ->
  NameSlot (callState d next) (Datatypes.S i) v.
Proof.
  intros I Read. unfold NameSlot in *. rewrite call_stack.
  replace (8*Datatypes.S i)%nat with (8+8*i)%nat by lia.
  assert (Restore : offset (callSP d) 8 = regs d RSP) by exact (call_return_stack d).
  rewrite <- offset_add, Restore.
  change (load 8 (store 8 (dmem d) (callSP d) (U next))
    (offset (regs d RSP) (8*i)) = Some (U v)).
  rewrite store_preserves_disjoint_word; [exact Read|].
  intros j k J K Eq. rewrite <- Restore in Eq. rewrite !offset_add in Eq.
  apply offset_injective in Eq; unfold wordModulus; lia.
Qed.

Definition readyReader d start := burned (setReg d RDI start).

Record AtRomName b G m start count base ret origin s : Prop := {
  reader_pc : pc s = romNamePC b;
  reader_memory : MemRel G m (dmem (machine s));
  reader_bounds : FrameBounds G (machine s) 0;
  reader_sp : regs (machine s) RSP = sub (sub (regs origin RSP) (W 40)) (W 8);
  reader_distance : U (regs (machine s) RSP) = U (regs origin RSP) - 48;
  reader_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  reader_fuel : U (regs (machine s) R14) = U (regs origin R14) - 1;
  reader_argument : regs (machine s) RDI = start;
  reader_return : load 8 (dmem (machine s)) (regs (machine s) RSP) =
    Some (U (afterRomNameCall b));
  reader_cursor : NameSlot (machine s) 1 start;
  reader_count : NameSlot (machine s) 2 count;
  reader_base : NameSlot (machine s) 3 base;
  reader_caller_return : NameSlot (machine s) 6 ret;
  reader_vec : zmms (machine s) = zmms origin;
  reader_keep : NamesKept G origin (machine s);
  reader_image : RomNamesImage b (dmem (machine s))
}.

Lemma name_call_keeps b G m origin d next :
  NameFrame b G m origin d ->
  NamesKept G origin (callState d next).
Proof.
  intros [Memory Bounds Room Space SP Table Fuel Vec Keep Image] q Safe.
  rewrite (full_memory (call_effects d next)); [exact (Keep q Safe)|].
  intro Hit. destruct Safe as [Off|Above].
  - exact (Off (@call_region_stack G d 5 Bounds Room q Hit)).
  - destruct Hit as [j [J Eq]]. subst q.
    rewrite (@call_byte_unsigned G d j Room J), SP, subtract_small in Above by lia. lia.
Qed.

Lemma name_reader_post b G m origin d start count base ret :
  LayoutOk G -> RomNamesOffStack b G -> NameFrame b G m origin d ->
  NameArgs d start count base ret -> 0 < U (regs origin R14) ->
  AtRomName b G m start count base ret origin
    (State (callState (readyReader d start) (afterRomNameCall b)) (romNamePC b)).
Proof.
  intros Layout Apart Frame [Start Count Base RetWord] Positive.
  pose proof (name_call_keeps b G m origin d (afterRomNameCall b) Frame) as Kept.
  destruct Frame as [Memory Bounds Room Space SP Table Fuel Vec Keep Image].
  pose (t := readyReader d start).
  destruct (@physical_call_push G m t 5 (afterRomNameCall b) Layout Memory Bounds Room)
    as [Pushed Stack].
  constructor; cbn [pc machine].
  - reflexivity.
  - exact Pushed.
  - exact Stack.
  - rewrite call_stack. change (sub (regs d RSP) (W 8) = sub (sub (regs origin RSP) (W 40)) (W 8)).
    now rewrite SP.
  - rewrite call_stack. change (U (callSP d) = U (regs origin RSP) - 48).
    rewrite (@call_sp_unsigned G d Room), SP, subtract_small by lia. lia.
  - exact Table.
  - rewrite call_register by discriminate. unfold readyReader.
    assert (Before : U (regs (setReg d RDI start) R14) = U (regs origin R14)).
    { exact (f_equal U Fuel). }
    rewrite burned_positive_value, Before; lia.
  - reflexivity.
  - apply call_return_word.
  - exact (name_call_slot t (afterRomNameCall b) 0 start ltac:(lia) Start).
  - exact (name_call_slot t (afterRomNameCall b) 1 count ltac:(lia) Count).
  - exact (name_call_slot t (afterRomNameCall b) 2 base ltac:(lia) Base).
  - exact (name_call_slot t (afterRomNameCall b) 5 ret ltac:(lia) RetWord).
  - exact Vec.
  - exact Kept.
  - intros i v Cell. rewrite (full_memory (call_effects t (afterRomNameCall b))).
    + exact (Image i v Cell).
    + intro Hit. apply (Apart i).
      * change (i < List.length (map B romNamesBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * exact (@call_region_stack G t 5 Bounds Room _ Hit).
Qed.

Definition readerBranch b d :=
  if U (regs d R14) =? 0 then exhaustedPC b else romNamesOffset b 65.

Lemma rom_name_fuel b d start n Q :
  RomNamesImage b (dmem d) -> NameSlot d 0 start ->
  romNamesRun b n Q (State (readyReader d start) (readerBranch b d)) ->
  romNamesRun b (3+n) Q (State d (romNamesOffset b 51)).
Proof.
  intros Image Read Next.
  eapply (rom_names_step b _ _ d _ _ _ (rom_names_op_51 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U start).
  split; [rewrite name_sp0; exact Read|]. rewrite W_U, writeReg64. cbn [All].
  eapply (rom_names_step b _ _ (setReg d RDI start) _ _ _ (rom_names_op_55 b));
    [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (romNamesRun b (Datatypes.S n) Q
    (State (burned (setReg d RDI start)) (romNamesOffset b 59))).
  eapply (rom_names_step b _ _ _ _ _ _ (rom_names_op_59 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  change (regs (setReg d RDI start) R14) with (regs d R14).
  unfold readerBranch in Next. destruct (U (regs d R14) =? 0); exact Next.
Qed.

Lemma rom_name_call b G m origin d start count base ret :
  LayoutOk G -> RomNamesOffStack b G -> NameFrame b G m origin d ->
  NameArgs d start count base ret -> 0 < U (regs origin R14) ->
  romNamesRun b 4 (AtRomName b G m start count base ret origin)
    (State d (romNamesOffset b 51)).
Proof.
  intros Layout Apart Frame Args Fuel.
  pose proof (nf_image _ _ _ _ _ Frame) as Image.
  apply (rom_name_fuel b d start 1 _ Image (na_start _ _ _ _ _ Args)).
  assert (NZ : (U (regs d R14) =? 0) = false).
  { rewrite (nf_fuel _ _ _ _ _ Frame). apply Z.eqb_neq. lia. }
  unfold readerBranch. rewrite NZ.
  pose (t := readyReader d start).
  eapply (rom_names_step b _ _ t _ _ _ (rom_names_op_65 b)); [exact Image|].
  cbn [interp]. refine (call_write _ t (afterRomNameCall b) (romNamePC b) _ _).
  - exact (@call_owned G m t 5 Layout (nf_memory _ _ _ _ _ Frame)
      (nf_bounds _ _ _ _ _ Frame) (nf_room _ _ _ _ _ Frame)).
  - exact (name_reader_post b G m origin d start count base ret Layout Apart Frame Args Fuel).
Qed.

Definition NamesExhausted b G m start origin s :=
  pc s = exhaustedPC b /\ MemRel G m (dmem (machine s)) /\
  regs (machine s) R14 = sub (regs origin R14) (W 1) /\
  regs (machine s) RDI = start /\ NamesKept G origin (machine s).

Lemma rom_name_empty_fuel b G m origin d start :
  NameFrame b G m origin d -> NameSlot d 0 start -> U (regs origin R14) = 0 ->
  romNamesRun b 3 (NamesExhausted b G m start origin) (State d (romNamesOffset b 51)).
Proof.
  intros Frame Start Zero.
  apply (rom_name_fuel b d start 0 _ (nf_image _ _ _ _ _ Frame) Start).
  unfold readerBranch. rewrite (nf_fuel _ _ _ _ _ Frame), Zero, Z.eqb_refl.
  change (NamesExhausted b G m start origin (State (readyReader d start) (exhaustedPC b))).
  split; [reflexivity|]. split; [exact (nf_memory _ _ _ _ _ Frame)|].
  split.
  - change (sub (regs d R14) (W 1) = sub (regs origin R14) (W 1)).
    now rewrite (nf_fuel _ _ _ _ _ Frame).
  - split; [reflexivity|exact (nf_keep _ _ _ _ _ Frame)].
Qed.

Local Opaque romNamesRun.
Theorem rom_names_dispatch b G m start count base ret s :
  LayoutOk G -> RomNamesOffStack b G -> RomNamesEntry b G m start count base ret s ->
  if eqb count (W 0) then
    romNamesRun b 14 (NamesReturned b G m start ret (machine s)) s
  else if U (regs (machine s) R14) =? 0 then
    romNamesRun b 13 (NamesExhausted b G m start (machine s)) s
  else
    romNamesRun b 14 (AtRomName b G m start count base ret (machine s)) s.
Proof.
  intros Layout Apart Entry.
  destruct (eqb count (W 0)) eqn:Test.
  - apply (rom_names_head b G m start count base ret s 4 _ Layout Apart Entry).
    intros d Frame [Start Count Base RetWord]. unfold afterCount. rewrite Test.
    exact (rom_names_empty b G m (machine s) d start ret Frame Start RetWord).
  - destruct (U (regs (machine s) R14) =? 0) eqn:Fuel.
    + apply (rom_names_head b G m start count base ret s 3 _ Layout Apart Entry).
      intros d Frame [Start Count Base RetWord]. unfold afterCount. rewrite Test.
      apply Z.eqb_eq in Fuel.
      exact (rom_name_empty_fuel b G m (machine s) d start Frame Start Fuel).
    + apply (rom_names_head b G m start count base ret s 4 _ Layout Apart Entry).
      intros d Frame Args. unfold afterCount. rewrite Test.
      apply Z.eqb_neq in Fuel. pose proof (U_range (regs (machine s) R14)).
      exact (rom_name_call b G m (machine s) d start count base ret Layout Apart Frame Args
        ltac:(lia)).
Qed.

End X64RomNamesDispatch.
Print Assumptions X64RomNamesDispatch.rom_names_dispatch.
