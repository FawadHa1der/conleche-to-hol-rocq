(** The first CALL selected by the loaded tag. Only a nonzero tag
    reloads the original cursor and adds one for the recursive reader.
    A zero counter reaches ca_exhausted before pushing a return word. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64FullFrame X64CompilerBin X64CallHoare X64CheckerCallBytes X64PresizeGroups
  X64RomNamesBytes X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomNameTag
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  X64CompilerBin X64CallHoare X64CheckerCallBytes X64PresizeGroups
  X64RomNamesBytes X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomNameTag
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomNameDispatch.
Local Opaque load checkerTable.

Definition tagSetup tag := if UB tag =? 0 then 0%nat else 2%nat.
Definition tagSteps tag := (14 + (tagSetup tag + 3))%nat.
Definition tagBurnAt tag := if UB tag =? 0 then 64%nat else 133%nat.
Definition tagTarget b tag := if UB tag =? 0 then anonPC b else romNamePC b.
Definition tagReturn b tag := if UB tag =? 0 then afterAnonCall b else afterParentCall b.
Definition tagCallee tag := if UB tag =? 0 then "ca_f_intern_nanon" else "ca_f_rom_name".
Definition TagArgument start tag d :=
  UB tag <> 0 -> regs d RDI = add start (W 1).

Lemma tag_burn b tag :
  RomNameEncoding b (tagBurnAt tag) 4 (Bin Sub (Reg R14) (Imm 1)).
Proof.
  unfold tagBurnAt. destruct (UB tag =? 0); [apply rom_name_op_64|apply rom_name_op_133].
Qed.
Lemma tag_below b tag :
  RomNameEncoding b (tagBurnAt tag + 4) 6 (JumpIf CB "ca_exhausted").
Proof.
  unfold tagBurnAt. destruct (UB tag =? 0); [exact (rom_name_op_68 b)|exact (rom_name_op_137 b)].
Qed.
Lemma tag_call b tag :
  RomNameEncoding b (tagBurnAt tag + 4 + 6) 5 (Call (tagCallee tag)).
Proof.
  unfold tagBurnAt, tagCallee. destruct (UB tag =? 0);
    [exact (rom_name_op_74 b)|exact (rom_name_op_143 b)].
Qed.
Lemma tag_target b tag : romNameLabels b (tagCallee tag) = tagTarget b tag.
Proof. unfold tagCallee, tagTarget. destruct (UB tag =? 0); reflexivity. Qed.
Lemma tag_return b tag :
  romNameOffset b (tagBurnAt tag + 4 + 6 + 5) = tagReturn b tag.
Proof. unfold tagBurnAt, tagReturn. destruct (UB tag =? 0); reflexivity. Qed.

Definition advanceCursor d start :=
  let v := add (W 1) start in
  setReg (setFlags (setReg d RDI start) (addFlags (W 1) start v)) RDI v.

Lemma tag_prepare b G m start ret tag origin d n Q :
  TagFrame b G m start ret tag origin d ->
  (forall t, TagFrame b G m start ret tag origin t -> TagArgument start tag t ->
    romNameRun b n Q (State t (romNameOffset b (tagBurnAt tag)))) ->
  romNameRun b (tagSetup tag+n) Q (State d (afterTag b tag)).
Proof.
  intros Frame Next.
  pose proof (tf_frame _ _ _ _ _ _ _ _ Frame) as F.
  pose proof (rf_image _ _ _ _ _ F) as Image.
  unfold tagSetup, afterTag. unfold tagBurnAt in Next.
  destruct (UB tag =? 0) eqn:Test.
  - apply (Next d Frame). unfold TagArgument. intro Nonzero.
    apply Z.eqb_eq in Test. contradiction.
  - eapply (rom_name_step b _ _ d _ _ _ (rom_name_op_125 b)); [exact Image|].
    cbn [interp readOp readRM]. apply readMem_wp. exists (U start).
    split; [rewrite name_sp0; exact (tf_cursor _ _ _ _ _ _ _ _ Frame)|].
    rewrite W_U, writeReg64. cbn [All].
    eapply (rom_name_step b _ _ (setReg d RDI start) _ _ _ (rom_name_op_129 b));
      [exact Image|].
    cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
    apply (Next (advanceCursor d start)).
    + apply (tag_unchanged b G m start ret tag origin d _ Frame). constructor; reflexivity.
    + intro Nonzero. change (add (W 1) start = add start (W 1)). apply add_comm.
Qed.

Lemma tag_ready b G m start ret tag s n Q :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s -> tagAt m start = Some tag ->
  (forall d, TagFrame b G m start ret tag (machine s) d -> TagArgument start tag d ->
    romNameRun b n Q (State d (romNameOffset b (tagBurnAt tag)))) ->
  romNameRun b (14+(tagSetup tag+n)) Q s.
Proof.
  intros Layout Table Apart Entry Tag Next.
  apply (rom_name_tag b G m start ret s tag (tagSetup tag+n)%nat Q Layout Table Apart Entry Tag).
  intros d Frame.
  exact (tag_prepare b G m start ret tag (machine s) d n Q Frame Next).
Qed.

Lemma reader_call_slot d next i v :
  (i <= 14)%nat -> NameSlot d i v ->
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

Lemma reader_call_keeps b G m origin d next :
  ReaderFrame b G m origin d ->
  NamesKept G origin (callState d next).
Proof.
  intros [Memory Bounds Room Space SP Table Fuel Vec Keep Image] q Safe.
  rewrite (full_memory (call_effects d next)); [exact (Keep q Safe)|].
  intro Hit. destruct Safe as [Off|Above].
  - exact (Off (@call_region_stack G d 14 Bounds Room q Hit)).
  - destruct Hit as [j [J Eq]]. subst q.
    rewrite (@call_byte_unsigned G d j Room J), SP, subtract_small in Above by lia. lia.
Qed.

Record AtTagCall b G m start ret tag origin s : Prop := {
  tc_pc : pc s = tagTarget b tag;
  tc_memory : MemRel G m (dmem (machine s));
  tc_bounds : FrameBounds G (machine s) 0;
  tc_sp : regs (machine s) RSP = sub (sub (regs origin RSP) (W 112)) (W 8);
  tc_distance : U (regs (machine s) RSP) = U (regs origin RSP) - 120;
  tc_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  tc_fuel : U (regs (machine s) R14) = U (regs origin R14) - 1;
  tc_argument : TagArgument start tag (machine s);
  tc_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U (tagReturn b tag));
  tc_cursor : NameSlot (machine s) 1 start;
  tc_tag : NameSlot (machine s) 2 (W (UB tag));
  tc_caller_return : NameSlot (machine s) 15 ret;
  tc_vec : zmms (machine s) = zmms origin;
  tc_keep : NamesKept G origin (machine s);
  tc_image : RomNameImage b (dmem (machine s))
}.

Lemma tag_push b G m start ret tag origin d :
  LayoutOk G -> RomNameOffStack b G ->
  TagFrame b G m start ret tag origin d -> TagArgument start tag d ->
  0 < U (regs origin R14) ->
  AtTagCall b G m start ret tag origin
    (State (callState (burned d) (tagReturn b tag)) (tagTarget b tag)).
Proof.
  intros Layout Apart [Frame Cursor Tag RetWord] Argument Positive.
  pose proof (reader_call_keeps b G m origin d (tagReturn b tag) Frame) as Kept.
  destruct Frame as [Memory Bounds Room Space SP Table Fuel Vec Keep Image].
  destruct (@physical_call_push G m (burned d) 14 (tagReturn b tag) Layout Memory Bounds Room)
    as [Pushed Stack].
  constructor; cbn [pc machine].
  - reflexivity.
  - exact Pushed.
  - exact Stack.
  - rewrite call_stack.
    change (sub (regs d RSP) (W 8) = sub (sub (regs origin RSP) (W 112)) (W 8)).
    now rewrite SP.
  - rewrite call_stack. change (U (callSP d) = U (regs origin RSP) - 120).
    rewrite (@call_sp_unsigned G d Room), SP, subtract_small by lia. lia.
  - exact Table.
  - rewrite call_register by discriminate. rewrite burned_positive_value by (rewrite Fuel; exact Positive).
    now rewrite Fuel.
  - exact Argument.
  - apply call_return_word.
  - exact (reader_call_slot (burned d) (tagReturn b tag) 0 start ltac:(lia) Cursor).
  - exact (reader_call_slot (burned d) (tagReturn b tag) 1 (W (UB tag)) ltac:(lia) Tag).
  - exact (reader_call_slot (burned d) (tagReturn b tag) 14 ret ltac:(lia) RetWord).
  - exact Vec.
  - exact Kept.
  - intros i v Cell. rewrite (full_memory (call_effects (burned d) (tagReturn b tag))).
    + exact (Image i v Cell).
    + intro Hit. apply (Apart i).
      * change (i < List.length (map B romNameBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * exact (@call_region_stack G (burned d) 14 Bounds Room _ Hit).
Qed.

Lemma tag_consume b d tag n Q :
  RomNameImage b (dmem d) ->
  romNameRun b n Q (State (burned d)
    (if U (regs d R14) =? 0 then exhaustedPC b else romNameOffset b (tagBurnAt tag + 4 + 6))) ->
  romNameRun b (2+n) Q (State d (romNameOffset b (tagBurnAt tag))).
Proof.
  intros Image Next.
  eapply (rom_name_step b _ _ d _ _ _ (tag_burn b tag)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (romNameRun b (Datatypes.S n) Q
    (State (burned d) (romNameOffset b (tagBurnAt tag + 4)))).
  eapply (rom_name_step b _ _ _ _ _ _ (tag_below b tag)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  destruct (U (regs d R14) =? 0); exact Next.
Qed.

Lemma tag_call_step b d tag (Q : state -> Prop) :
  RomNameImage b (dmem d) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState d (tagReturn b tag)) (tagTarget b tag)) ->
  romNameRun b 1 Q (State d (romNameOffset b (tagBurnAt tag + 4 + 6))).
Proof.
  intros Image Owned Next.
  eapply (rom_name_step b _ _ d _ _ _ (tag_call b tag)); [exact Image|].
  cbn [interp]. rewrite tag_target, tag_return.
  exact (call_write Q d (tagReturn b tag) (tagTarget b tag) Owned Next).
Qed.

Definition TagExhausted b G m start ret tag origin s :=
  pc s = exhaustedPC b /\ MemRel G m (dmem (machine s)) /\
  regs (machine s) R14 = sub (regs origin R14) (W 1) /\
  NameSlot (machine s) 0 start /\ NameSlot (machine s) 1 (W (UB tag)) /\
  NameSlot (machine s) 14 ret /\ NamesKept G origin (machine s).

Theorem rom_name_exhausted b G m start ret s tag :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s -> tagAt m start = Some tag ->
  U (regs (machine s) R14) = 0 ->
  romNameRun b (14+(tagSetup tag+2)) (TagExhausted b G m start ret tag (machine s)) s.
Proof.
  intros Layout Table Apart Entry Tag Zero.
  apply (tag_ready b G m start ret tag s 2 _ Layout Table Apart Entry Tag).
  intros d [Frame Cursor Slot RetWord] Arg.
  apply (tag_consume b d tag 0 _ (rf_image _ _ _ _ _ Frame)).
  rewrite (rf_fuel _ _ _ _ _ Frame), Zero, Z.eqb_refl.
  change (TagExhausted b G m start ret tag (machine s) (State (burned d) (exhaustedPC b))).
  split; [reflexivity|]. split; [exact (rf_memory _ _ _ _ _ Frame)|].
  split.
  - change (sub (regs d R14) (W 1) = sub (regs (machine s) R14) (W 1)).
    now rewrite (rf_fuel _ _ _ _ _ Frame).
  - split; [exact Cursor|]. split; [exact Slot|].
    split; [exact RetWord|exact (rf_keep _ _ _ _ _ Frame)].
Qed.

Local Opaque romNameRun.
Theorem rom_name_valid b G m start ret s tag :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m start ret s -> tagAt m start = Some tag ->
  0 < U (regs (machine s) R14) ->
  romNameRun b (tagSteps tag) (AtTagCall b G m start ret tag (machine s)) s.
Proof.
  intros Layout Table Apart Entry Tag Positive. unfold tagSteps.
  apply (tag_ready b G m start ret tag s 3 _ Layout Table Apart Entry Tag).
  intros d StateFrame Arg.
  pose proof (tf_frame _ _ _ _ _ _ _ _ StateFrame) as Frame.
  pose proof (rf_image _ _ _ _ _ Frame) as Image.
  apply (tag_consume b d tag 1 _ Image).
  assert (NZ : (U (regs d R14) =? 0) = false).
  { rewrite (rf_fuel _ _ _ _ _ Frame). apply Z.eqb_neq. lia. }
  rewrite NZ. apply (tag_call_step b (burned d) tag _ Image).
  - exact (@call_owned G m (burned d) 14 Layout (rf_memory _ _ _ _ _ Frame)
      (rf_bounds _ _ _ _ _ Frame) (rf_room _ _ _ _ _ Frame)).
  - exact (tag_push b G m start ret tag (machine s) d Layout Apart StateFrame Arg Positive).
Qed.

Theorem recursive_parent b G m start ret tag origin s :
  AtTagCall b G m start ret tag origin s -> UB tag <> 0 ->
  Z.of_nat (stackLow G) + 120 <= U (regs (machine s) RSP) ->
  RomNameEntry b G m (add start (W 1)) (afterParentCall b) s.
Proof.
  intros [Target Memory Bounds SP Distance Table Fuel Argument Ret C T Old Vec Keep Image]
    Nonzero Space.
  unfold tagTarget in Target. unfold tagReturn in Ret.
  rewrite (proj2 (Z.eqb_neq _ _) Nonzero) in Target, Ret.
  constructor; [exact Target|exact Memory|exact Bounds|exact Space|exact Table|
    exact Ret|exact (Argument Nonzero)|exact Image].
Qed.

Local Transparent romNameRun.
Lemma rom_name_post b n (P Q : state -> Prop) s :
  (forall t, P t -> Q t) -> romNameRun b n P s -> romNameRun b n Q s.
Proof.
  intros Next. revert s. induction n as [|n IH]; intros s Run.
  - apply Next. exact Run.
  - cbn [romNameRun] in Run |- *. eapply All_mono; [exact IH|exact Run].
Qed.

Lemma rom_name_continue b n k (P Q : state -> Prop) s :
  romNameRun b n P s -> (forall t, P t -> romNameRun b k Q t) ->
  romNameRun b (n+k) Q s.
Proof.
  revert s. induction n as [|n IH]; intros s Run Next.
  - apply Next. exact Run.
  - cbn [romNameRun] in Run |- *. eapply All_mono; [|exact Run].
    intros t Prefix. apply IH; assumption.
Qed.

Local Opaque romNameRun.
Theorem rom_name_two_calls b G m s :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameOffStack b G ->
  RomNameEntry b G m (W 0) (afterRomNameCall b) s ->
  Z.of_nat (stackLow G) + 240 <= U (regs (machine s) RSP) ->
  2 <= U (regs (machine s) R14) ->
  tagAt m (W 0) = Some (B 1) -> tagAt m (W 1) = Some (B 0) ->
  romNameRun b 36 (fun t => exists u,
    AtTagCall b G m (W 0) (afterRomNameCall b) (B 1) (machine s) u /\
    AtTagCall b G m (W 1) (afterParentCall b) (B 0) (machine u) t) s.
Proof.
  intros Layout Table Apart Entry Space Fuel First Second.
  pose proof (rom_name_valid b G m (W 0) (afterRomNameCall b) s (B 1)
    Layout Table Apart Entry First ltac:(lia)) as Run.
  apply (rom_name_continue b 19 17 _ _ s Run).
  intros u Parent.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Parent) as SP.
  pose proof (tc_fuel _ _ _ _ _ _ _ _ Parent) as Left.
  assert (Next : RomNameEntry b G m (W 1) (afterParentCall b) u).
  { exact (recursive_parent b G m (W 0) (afterRomNameCall b) (B 1) (machine s) u
      Parent ltac:(change (1 <> 0); lia) ltac:(lia)). }
  pose proof (rom_name_valid b G m (W 1) (afterParentCall b) u (B 0)
    Layout Table Apart Next Second ltac:(lia)) as Last.
  eapply rom_name_post; [|exact Last]. intros t Anon.
  exists u. split; assumption.
Qed.

End X64RomNameDispatch.
Print Assumptions X64RomNameDispatch.rom_name_two_calls.
Print Assumptions X64RomNameDispatch.rom_name_valid.
Print Assumptions X64RomNameDispatch.rom_name_exhausted.
Print Assumptions X64RomNameDispatch.recursive_parent.
