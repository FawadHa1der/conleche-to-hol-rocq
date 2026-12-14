(** First lookup in ca_f_intern_nanon. The prologue checks 272 bytes
    for the full call chain, but subtracts only 48 for its own six words.
    The hash argument is reloaded from slot zero. At the first CALL the
    remaining stack distance is sufficient for either lookup or push. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64FullFrame X64MemoryOwnership X64CompilerBin X64CallHoare
  X64SetupStoreBytes X64CheckerCallBytes X64CheckAPinStart X64PresizeFrame
  X64PresizeGroups X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomNameDispatch X64InternNanonBytes AguaLHeapView AguaLCompilerLeaf
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64FullFrame X64MemoryOwnership X64CompilerBin X64CallHoare
  X64SetupStoreBytes X64CheckerCallBytes X64CheckAPinStart X64PresizeFrame
  X64PresizeGroups X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomNameDispatch X64InternNanonBytes AguaLHeapView AguaLCompilerLeaf
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InternNanonHead.

Definition InternNanonOffStack b G :=
  forall i, (i < 305)%nat -> ~ InStack G (Z.to_nat (U (internNanonOffset b i))).
Definition nanonHash := W 14695981039346656037.

Record InternNanonEntry b G m ret s : Prop := {
  ne_pc : pc s = anonPC b;
  ne_memory : MemRel G m (dmem (machine s));
  ne_bounds : FrameBounds G (machine s) 0;
  ne_space : Z.of_nat (stackLow G) + 272 <= U (regs (machine s) RSP);
  ne_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  ne_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret);
  ne_image : InternNanonImage b (dmem (machine s))
}.

Lemma first_nanon_entry b G m start ret origin s :
  AtTagCall b G m start ret (B 0) origin s ->
  Z.of_nat (stackLow G) + 272 <= U (regs (machine s) RSP) ->
  InternNanonImage b (dmem (machine s)) ->
  InternNanonEntry b G m (afterAnonCall b) s.
Proof.
  intros [At Memory Bounds SP Distance Table Fuel Arg Ret C T Caller Vec Keep Code]
    Space Image.
  constructor; [exact At|exact Memory|exact Bounds|exact Space|exact Table|exact Ret|exact Image].
Qed.

Record NanonFrame b G m origin d : Prop := {
  nn_memory : MemRel G m (dmem d);
  nn_bounds : FrameBounds G d 6;
  nn_room : CallRoom G d;
  nn_space : Z.of_nat (stackLow G) + 272 <= U (regs origin RSP);
  nn_sp : regs d RSP = sub (regs origin RSP) (W 48);
  nn_table : U (regs d R15) = Z.of_nat (tableAddress G);
  nn_vec : zmms d = zmms origin;
  nn_keep : NamesKept G origin d;
  nn_image : InternNanonImage b (dmem d)
}.

Lemma nanon_slot_ret origin d ret :
  regs d RSP = sub (regs origin RSP) (W 48) ->
  load 8 (dmem d) (regs origin RSP) = Some (U ret) -> NameSlot d 6 ret.
Proof.
  intros SP Read. unfold NameSlot. rewrite SP.
  change (load 8 (dmem d) (add (sub (regs origin RSP) (W 48)) (W 48)) = Some (U ret)).
  now rewrite sub_add_restore.
Qed.

(** Any write to a complete word of the six-slot frame preserves
    the physical heap, caller bytes, and every byte of this nanon block. *)
Lemma nanon_frame_store b G m origin d i v :
  LayoutOk G -> InternNanonOffStack b G -> NanonFrame b G m origin d ->
  (i+8 <= 48)%nat ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) i) = Some old) /\
  NanonFrame b G m origin (pinWrite d i v).
Proof.
  intros Layout Apart [Memory Bounds Room Space SP Table Vec Keep Image] Fit.
  assert (Region : StackAddresses G (region (offset (regs d RSP) i) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 6 (i+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 6 (i+j) Bounds ltac:(lia)). }
  split.
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) i) j)).
    apply (mem_stack Memory). apply Region. exists j. split; [exact J|reflexivity].
  - constructor.
    + unfold pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) i) 8).
      * exact Layout.
      * exact Memory.
      * exact Region.
      * apply frame_store.
      * apply store_ownership.
    + exact Bounds.
    + exact Room.
    + exact Space.
    + exact SP.
    + exact Table.
    + exact Vec.
    + intros q Safe. rewrite pin_write_outside; [exact (Keep q Safe)|].
      intro Hit. destruct Safe as [Off|Above]; [exact (Off (Region q Hit))|].
      destruct Hit as [j [J Eq]]. subst q. rewrite SP, offset_add in Above.
      change (U (regs origin RSP) <=
        U (offset (sub (regs origin RSP) (W (8*Z.of_nat 6))) (i+j))) in Above.
      rewrite frame_byte_unsigned in Above by lia. lia.
    + intros k x Cell. rewrite pin_write_outside; [exact (Image k x Cell)|].
      intro Hit. apply (Apart k).
      * change (k < List.length (map B internNanonBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * exact (Region _ Hit).
Qed.

Local Opaque load.

Lemma nanon_unchanged b G m origin d t :
  NanonFrame b G m origin d -> Unchanged d t -> NanonFrame b G m origin t.
Proof.
  intros [Memory Bounds Room Space SP Table Vec Keep Image] [M V P F T].
  constructor.
  - now rewrite M.
  - unfold FrameBounds, frameTop. rewrite P. exact Bounds.
  - unfold CallRoom. rewrite P. exact Room.
  - exact Space.
  - now rewrite P.
  - now rewrite T.
  - now rewrite V.
  - unfold NamesKept. rewrite M. exact Keep.
  - now rewrite M.
Qed.

Definition nanonTested d limit :=
  let dist := sub (regs d RSP) limit in
  setFlags (setReg (setReg d RAX (regs d RSP)) RAX dist)
    (subFlags dist (W 272) (sub dist (W 272))).
Definition nanonReserved d :=
  let old := regs d RSP in
  setReg (setFlags d (subFlags old (W 48) (sub old (W 48)))) RSP (sub old (W 48)).

Lemma nanon_enough d limit : U limit + 272 <= U (regs d RSP) ->
  test CB (status (nanonTested d limit)) = false.
Proof.
  intro Room. unfold nanonTested. cbn [setFlags status]. rewrite cmp_unsigned_below.
  apply Z.ltb_ge. change (272 <= U (sub (regs d RSP) limit)).
  rewrite sub_unsigned. pose proof (U_range limit). pose proof (U_range (regs d RSP)).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma nanon_locals_bounds G d :
  FrameBounds G d 0 -> Z.of_nat (stackLow G) + 272 <= U (regs d RSP) ->
  FrameBounds G (nanonReserved d) 6 /\ CallRoom G (nanonReserved d).
Proof.
  intros Bounds Space.
  assert (New : U (regs (nanonReserved d) RSP) = U (regs d RSP) - 48).
  { change (U (sub (regs d RSP) (W 48)) = U (regs d RSP) - 48).
    apply subtract_small. lia. }
  unfold FrameBounds, frameTop in Bounds. unfold FrameBounds, frameTop, CallRoom.
  rewrite New. lia.
Qed.

Lemma intern_nanon_stack b n Q d limit :
  InternNanonImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 272 <= U (regs d RSP) ->
  internNanonRun b n Q (State (nanonReserved (nanonTested d limit)) (internNanonOffset b 23)) ->
  internNanonRun b (5+n) Q (State d (anonPC b)).
Proof.
  intros Image Read Room Next. rewrite <- intern_nanon_start.
  eapply (intern_nanon_step b _ _ d _ _ _ (intern_nanon_op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (intern_nanon_step b _ _ _ _ _ _ (intern_nanon_op_3 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (intern_nanon_step b _ _ _ _ _ _ (intern_nanon_op_7 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (internNanonRun b (2+n) Q (State (nanonTested d limit) (internNanonOffset b 13))).
  eapply (intern_nanon_step b _ _ _ _ _ _ (intern_nanon_op_13 b)); [exact Image|].
  cbn [interp]. rewrite (nanon_enough d limit Room). cbn [All].
  eapply (intern_nanon_step b _ _ _ _ _ _ (intern_nanon_op_19 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Record NanonLocals b G m ret origin d : Prop := {
  nl_frame : NanonFrame b G m origin d;
  nl_hash : NameSlot d 0 nanonHash;
  nl_ret : NameSlot d 6 ret
}.

Lemma nanon_arguments b G m ret origin d n Q :
  LayoutOk G -> InternNanonOffStack b G ->
  NanonFrame b G m origin d -> NameSlot d 6 ret -> regs d R14 = regs origin R14 ->
  (forall t, NanonLocals b G m ret origin t -> regs t R14 = regs origin R14 ->
    regs t RDI = W 0 -> regs t R8 = nanonHash ->
    internNanonRun b n Q (State t (internNanonOffset b 48))) ->
  internNanonRun b (4+n) Q (State d (internNanonOffset b 23)).
Proof.
  intros Layout Apart Frame Ret Fuel Next.
  pose (x := setReg d RAX nanonHash).
  assert (Same : Unchanged d x) by (constructor; reflexivity).
  pose proof (nanon_unchanged b G m origin d x Frame Same) as F1.
  destruct (nanon_frame_store b G m origin x 0 nanonHash Layout Apart F1 ltac:(lia))
    as [Owned F2].
  pose (y := pinWrite x 0 nanonHash).
  assert (Hash : NameSlot y 0 nanonHash) by exact (name_slot_store x 0 nanonHash).
  assert (Return : NameSlot y 6 ret).
  { exact (reader_slot_other x 0 6 nanonHash ret ltac:(lia) ltac:(lia) ltac:(lia)
      (reader_slot_unchanged d x 6 ret Same Ret)). }
  pose proof (nn_image _ _ _ _ _ F2) as Image.
  eapply (intern_nanon_step b _ _ d _ _ _ (intern_nanon_op_23 b));
    [exact (nn_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (intern_nanon_step b _ _ x _ _ _ (intern_nanon_op_33 b));
    [exact (nn_image _ _ _ _ _ F1)|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp. split; [exact Owned|].
  eapply (intern_nanon_step b _ _ y _ _ _ (intern_nanon_op_37 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (z := setReg y RDI (W 0)).
  eapply (intern_nanon_step b _ _ z _ _ _ (intern_nanon_op_44 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U nanonHash).
  split; [rewrite name_sp0; exact Hash|]. rewrite W_U, writeReg64. cbn [All].
  pose (t := setReg z R8 nanonHash).
  assert (Stable : Unchanged y t) by (constructor; reflexivity).
  apply (Next t); [|exact Fuel|reflexivity|reflexivity].
  constructor.
  - exact (nanon_unchanged b G m origin y t F2 Stable).
  - exact (reader_slot_unchanged y t 0 nanonHash Stable Hash).
  - exact (reader_slot_unchanged y t 6 ret Stable Return).
Qed.

Lemma nanon_call_keeps b G m origin d next :
  NanonFrame b G m origin d ->
  NamesKept G origin (callState d next).
Proof.
  intros [Memory Bounds Room Space SP Table Vec Keep Image] q Safe.
  rewrite (full_memory (call_effects d next)); [exact (Keep q Safe)|].
  intro Hit. destruct Safe as [Off|Above].
  - exact (Off (@call_region_stack G d 6 Bounds Room q Hit)).
  - destruct Hit as [j [J Eq]]. subst q.
    rewrite (@call_byte_unsigned G d j Room J), SP, subtract_small in Above by lia. lia.
Qed.

Record AtNanonFind b G m ret origin s : Prop := {
  find_pc : pc s = nanonFindPC b;
  find_memory : MemRel G m (dmem (machine s));
  find_bounds : FrameBounds G (machine s) 0;
  find_sp : regs (machine s) RSP = sub (sub (regs origin RSP) (W 48)) (W 8);
  find_distance : U (regs (machine s) RSP) = U (regs origin RSP) - 56;
  find_space : Z.of_nat (stackLow G) + 216 <= U (regs (machine s) RSP);
  find_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  find_fuel : U (regs (machine s) R14) = U (regs origin R14) - 1;
  find_tier : regs (machine s) RDI = W 0;
  find_hash : regs (machine s) R8 = nanonHash;
  find_return : load 8 (dmem (machine s)) (regs (machine s) RSP) =
    Some (U (afterNanonFind b));
  find_saved_hash : NameSlot (machine s) 1 nanonHash;
  find_saved_return : NameSlot (machine s) 7 ret;
  find_vec : zmms (machine s) = zmms origin;
  find_keep : NamesKept G origin (machine s);
  find_image : InternNanonImage b (dmem (machine s));
  find_before : exists d, NanonLocals b G m ret origin d /\
    machine s = callState (burned d) (afterNanonFind b)
}.

Lemma nanon_find_post b G m ret origin d :
  LayoutOk G -> InternNanonOffStack b G ->
  NanonLocals b G m ret origin d -> regs d R14 = regs origin R14 ->
  regs d RDI = W 0 -> regs d R8 = nanonHash -> 0 < U (regs origin R14) ->
  AtNanonFind b G m ret origin
    (State (callState (burned d) (afterNanonFind b)) (nanonFindPC b)).
Proof.
  intros Layout Apart Locals Fuel Tier Arg Positive.
  pose proof (nl_frame _ _ _ _ _ _ Locals) as Frame.
  pose proof (nanon_call_keeps b G m origin d (afterNanonFind b) Frame) as Kept.
  destruct Frame as [Memory Bounds Room Space SP Table Vec Keep Image].
  destruct (@physical_call_push G m (burned d) 6 (afterNanonFind b) Layout Memory Bounds Room)
    as [Pushed Stack].
  assert (Distance : U (regs (callState (burned d) (afterNanonFind b)) RSP) =
    U (regs origin RSP) - 56).
  { rewrite call_stack. change (U (callSP d) = U (regs origin RSP) - 56).
    rewrite (@call_sp_unsigned G d Room), SP, subtract_small by lia. lia. }
  constructor; cbn [pc machine].
  - reflexivity.
  - exact Pushed.
  - exact Stack.
  - rewrite call_stack.
    change (sub (regs d RSP) (W 8) = sub (sub (regs origin RSP) (W 48)) (W 8)).
    now rewrite SP.
  - exact Distance.
  - rewrite Distance. lia.
  - exact Table.
  - rewrite call_register by discriminate. rewrite burned_positive_value by (rewrite Fuel; exact Positive).
    now rewrite Fuel.
  - exact Tier.
  - exact Arg.
  - apply call_return_word.
  - exact (reader_call_slot (burned d) (afterNanonFind b) 0 nanonHash ltac:(lia)
      (nl_hash _ _ _ _ _ _ Locals)).
  - exact (reader_call_slot (burned d) (afterNanonFind b) 6 ret ltac:(lia)
      (nl_ret _ _ _ _ _ _ Locals)).
  - exact Vec.
  - exact Kept.
  - intros i v Cell. rewrite (full_memory (call_effects (burned d) (afterNanonFind b))).
    + exact (Image i v Cell).
    + intro Hit. apply (Apart i).
      * change (i < List.length (map B internNanonBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * exact (@call_region_stack G (burned d) 6 Bounds Room _ Hit).
  - exists d. split; [exact Locals|reflexivity].
Qed.

Lemma nanon_burn b d n Q :
  InternNanonImage b (dmem d) ->
  internNanonRun b n Q (State (burned d)
    (if U (regs d R14) =? 0 then exhaustedPC b else internNanonOffset b 58)) ->
  internNanonRun b (2+n) Q (State d (internNanonOffset b 48)).
Proof.
  intros Image Next.
  eapply (intern_nanon_step b _ _ d _ _ _ (intern_nanon_op_48 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (internNanonRun b (Datatypes.S n) Q (State (burned d) (internNanonOffset b 52))).
  eapply (intern_nanon_step b _ _ _ _ _ _ (intern_nanon_op_52 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry. destruct (U (regs d R14) =? 0); exact Next.
Qed.

Lemma nanon_lookup_call b G m ret origin d :
  LayoutOk G -> InternNanonOffStack b G ->
  NanonLocals b G m ret origin d -> regs d R14 = regs origin R14 ->
  regs d RDI = W 0 -> regs d R8 = nanonHash -> 0 < U (regs origin R14) ->
  internNanonRun b 3 (AtNanonFind b G m ret origin) (State d (internNanonOffset b 48)).
Proof.
  intros Layout Apart Locals Fuel Tier Arg Positive.
  pose proof (nl_frame _ _ _ _ _ _ Locals) as Frame.
  pose proof (nn_image _ _ _ _ _ Frame) as Image.
  apply (nanon_burn b d 1 _ Image).
  assert (NZ : (U (regs d R14) =? 0) = false).
  { rewrite Fuel. apply Z.eqb_neq. lia. }
  rewrite NZ.
  eapply (intern_nanon_step b _ _ (burned d) _ _ _ (intern_nanon_op_58 b)); [exact Image|].
  cbn [interp]. refine (call_write _ (burned d) (afterNanonFind b) (nanonFindPC b) _ _).
  - exact (@call_owned G m (burned d) 6 Layout (nn_memory _ _ _ _ _ Frame)
      (nn_bounds _ _ _ _ _ Frame) (nn_room _ _ _ _ _ Frame)).
  - exact (nanon_find_post b G m ret origin d Layout Apart Locals Fuel Tier Arg Positive).
Qed.

Lemma intern_nanon_post b n (P Q : state -> Prop) s :
  (forall t, P t -> Q t) -> internNanonRun b n P s -> internNanonRun b n Q s.
Proof.
  intros Next. revert s. induction n as [|n IH]; intros s Run.
  - apply Next. exact Run.
  - cbn [internNanonRun] in Run |- *. eapply All_mono; [exact IH|exact Run].
Qed.

Local Opaque internNanonRun.
Lemma intern_nanon_arguments b G m ret s n Q :
  LayoutOk G -> InternNanonOffStack b G -> InternNanonEntry b G m ret s ->
  (forall d, NanonLocals b G m ret (machine s) d -> regs d R14 = regs (machine s) R14 ->
    regs d RDI = W 0 -> regs d R8 = nanonHash ->
    internNanonRun b n Q (State d (internNanonOffset b 48))) ->
  internNanonRun b (9+n) Q s.
Proof.
  intros Layout Apart [Target Memory Bounds Space Base Ret Image] Next.
  destruct s as [d here]. cbn [pc] in Target. subst here.
  cbn [machine] in Memory, Bounds, Space, Base, Ret, Image, Next.
  pose (limit := address (stackLow G)).
  assert (Limit : U limit = Z.of_nat (stackLow G)).
  { apply address_value. pose proof (layout_stack_order Layout).
    pose proof (layout_stack_end Layout). lia. }
  assert (Read : load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit)).
  { change (load 8 (dmem d) (descriptor d 8) = Some (U limit)).
    rewrite (@descriptor_table_cell G d 8 Base). exact (mem_limit Memory). }
  apply (intern_nanon_stack b (4+n) Q d limit Image Read ltac:(lia)).
  pose (t := nanonReserved (nanonTested d limit)).
  destruct (nanon_locals_bounds G (nanonTested d limit) Bounds Space) as [Stack Room].
  assert (Frame : NanonFrame b G m d t).
  { constructor; [exact Memory|exact Stack|exact Room|exact Space|reflexivity|
      exact Base|reflexivity|intros q Safe; reflexivity|exact Image]. }
  exact (nanon_arguments b G m ret d t n Q Layout Apart Frame
    (nanon_slot_ret d t ret eq_refl Ret) eq_refl Next).
Qed.

Theorem intern_nanon_find b G m ret s :
  LayoutOk G -> InternNanonOffStack b G -> InternNanonEntry b G m ret s ->
  0 < U (regs (machine s) R14) ->
  internNanonRun b 12 (AtNanonFind b G m ret (machine s)) s.
Proof.
  intros Layout Apart Entry Positive.
  apply (intern_nanon_arguments b G m ret s 3 _ Layout Apart Entry).
  intros d Locals Fuel Tier Arg.
  exact (nanon_lookup_call b G m ret (machine s) d Layout Apart Locals Fuel Tier Arg Positive).
Qed.

Local Transparent internNanonRun.
Theorem intern_nanon_empty_fuel b G m ret s :
  LayoutOk G -> InternNanonOffStack b G -> InternNanonEntry b G m ret s ->
  U (regs (machine s) R14) = 0 ->
  internNanonRun b 11 (fun t => pc t = exhaustedPC b /\
    regs (machine t) R14 = sub (regs (machine s) R14) (W 1) /\
    NamesKept G (machine s) (machine t) /\ NameSlot (machine t) 6 ret) s.
Proof.
  intros Layout Apart Entry Zero.
  apply (intern_nanon_arguments b G m ret s 2 _ Layout Apart Entry).
  intros d [Frame Hash Ret] Fuel Tier Arg.
  apply (nanon_burn b d 0 _ (nn_image _ _ _ _ _ Frame)).
  rewrite Fuel, Zero, Z.eqb_refl.
  split; [reflexivity|]. split.
  - change (sub (regs d R14) (W 1) = sub (regs (machine s) R14) (W 1)).
    now rewrite Fuel.
  - split; [exact (nn_keep _ _ _ _ _ Frame)|exact Ret].
Qed.

(** A returning lookup may have touched its own stack words. Reconstruct
    the two live words from byte preservation at and above the callee RSP,
    without requiring equality of entire data memories. *)
Lemma nanon_saved_slot G d next t i v :
  LayoutOk G -> FrameBounds G d 6 -> CallRoom G d ->
  regs t RSP = regs d RSP -> NamesKept G (callState d next) t ->
  (i <= 6)%nat -> NameSlot d i v -> NameSlot t i v.
Proof.
  intros Layout Bounds Room SP Safe I Slot. unfold NameSlot in *.
  rewrite SP, <- Slot. apply load_ext. intros j J. rewrite offset_add.
  assert (Above : U (regs d RSP) <= U (offset (regs d RSP) (8*i+j))).
  { unfold offset. rewrite U_W.
    pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
    unfold FrameBounds, frameTop in Bounds. rewrite Z.mod_small by lia. lia. }
  rewrite Safe; [exact (@call_preserves_above G d next _ Room Above)|].
  right. rewrite call_stack, (@call_sp_unsigned G d Room). lia.
Qed.

Theorem nanon_after_find b G m ret origin s t :
  LayoutOk G -> InternNanonOffStack b G -> AtNanonFind b G m ret origin s ->
  MemRel G m (dmem t) ->
  regs t RSP = add (regs (machine s) RSP) (W 8) ->
  regs t R15 = regs (machine s) R15 ->
  zmms t = zmms (machine s) ->
  NamesKept G (machine s) t ->
  NanonLocals b G m ret origin t.
Proof.
  intros Layout Apart At Memory SP Table Vec Safe.
  destruct (find_before _ _ _ _ _ _ At) as [d [[Frame Hash Ret] Call]].
  assert (Restore : regs t RSP = regs d RSP).
  { rewrite SP, Call, call_stack, call_return_stack, burned_frame by discriminate.
    reflexivity. }
  pose proof (nn_bounds _ _ _ _ _ Frame) as Bounds.
  pose proof (nn_room _ _ _ _ _ Frame) as Room.
  constructor.
  - constructor.
    + exact Memory.
    + unfold FrameBounds, frameTop. rewrite Restore. exact Bounds.
    + unfold CallRoom. rewrite Restore. exact Room.
    + exact (nn_space _ _ _ _ _ Frame).
    + rewrite Restore. exact (nn_sp _ _ _ _ _ Frame).
    + rewrite Table. exact (find_table _ _ _ _ _ _ At).
    + rewrite Vec. exact (find_vec _ _ _ _ _ _ At).
    + intros q Outside. rewrite Safe; [exact (find_keep _ _ _ _ _ _ At q Outside)|].
      destruct Outside as [Off|High]; [left; exact Off|right].
      rewrite (find_distance _ _ _ _ _ _ At). lia.
    + intros i v Cell. rewrite Safe; [exact (find_image _ _ _ _ _ _ At i v Cell)|].
      left. apply Apart. change (i < List.length (map B internNanonBytes))%nat.
      apply nth_error_Some. rewrite Cell. discriminate.
  - rewrite Call in Safe. exact (nanon_saved_slot G (burned d) (afterNanonFind b)
      t 0 nanonHash Layout Bounds Room Restore Safe ltac:(lia) Hash).
  - rewrite Call in Safe. exact (nanon_saved_slot G (burned d) (afterNanonFind b)
      t 6 ret Layout Bounds Room Restore Safe ltac:(lia) Ret).
Qed.

End X64InternNanonHead.
Print Assumptions X64InternNanonHead.intern_nanon_find.
Print Assumptions X64InternNanonHead.intern_nanon_empty_fuel.
Print Assumptions X64InternNanonHead.nanon_after_find.
