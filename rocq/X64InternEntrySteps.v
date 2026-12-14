(** First path through ca_f_intern_reserved_pins. The same descriptor
    table supplies the lower stack limit and the length of array 128.
    The stack and array comparisons and the fuel subtraction determine
    all three unsigned branches before the CALL of ca_f_rom_names_to. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64FullFrame X64CallHoare X64CompilerBin X64SetupStoreBytes
  X64CheckerCallBytes X64PresizeFrame X64InternCallBytes X64InternEntryBytes
  AguaL AguaLCompilerLeaf AguaLCompilerFuel AguaLTable AguaLTableFacts AguaLHeapView
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLStatementPost
  AguaLPhysicalFrame AguaLStackOwnership AguaLPhysicalCallPush AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames X64FullFrame
  X64CallHoare X64CompilerBin X64SetupStoreBytes X64CheckerCallBytes X64PresizeFrame
  X64InternCallBytes X64InternEntryBytes AguaLCompilerLeaf AguaLCompilerFuel
  AguaLTable AguaLTableFacts AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InternEntrySteps.

Definition InternEntryOffStack b G :=
  forall i, (i < 71)%nat -> ~ InStack G (Z.to_nat (U (internEntryOffset b i))).

Lemma reserved_location :
  dom64 checkerTable (AguaL.tier0 128) = true /\
  AguaLTable.len64 checkerTable (AguaL.tier0 128) = 2584.
Proof. vm_compute. split; reflexivity. Qed.
Local Opaque checkerTable.

Lemma reserved_length G m d :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  load 8 (dmem d) (addr d (slot R15 2584)) = Some (U (AguaL.len64 m (AguaL.tier0 128))).
Proof.
  intros Table Memory Base. destruct reserved_location as [Dom Len].
  rewrite <- Table in Dom, Len.
  change (load 8 (dmem d) (descriptor d 2584) = Some (U (AguaL.len64 m (AguaL.tier0 128)))).
  rewrite (@descriptor_table_cell G d 2584 Base), <- Len.
  unfold AguaL.len64. rewrite (mem_size64 Memory _ Dom).
  exact (mem_length Memory (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Definition namesTested d limit :=
  let dist := sub (regs d RSP) limit in
  setFlags (setReg (setReg d RAX (regs d RSP)) RAX dist)
    (subFlags dist (W 48) (sub dist (W 48))).
Definition namesCompared d len := setFlags d (subFlags len (W 71) (sub len (W 71))).
Definition namesArguments d :=
  setReg (setReg (setReg d RDI (W 0)) R8 (W 51)) R9 (W 1).

Lemma names_enough d limit : U limit + 48 <= U (regs d RSP) ->
  test CB (status (namesTested d limit)) = false.
Proof.
  intro Room. unfold namesTested. cbn [setFlags status]. rewrite cmp_unsigned_below.
  apply Z.ltb_ge. change (48 <= U (sub (regs d RSP) limit)).
  rewrite sub_unsigned. pose proof (U_range limit). pose proof (U_range (regs d RSP)).
  rewrite Z.mod_small by lia. lia.
Qed.

(** The SUB after the stack check reserves the same five words as
    presize_tables. Reuse its physical stack transformation and bounds. *)
Lemma names_stack_guard b n Q d limit :
  InternEntryImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 48 <= U (regs d RSP) ->
  internEntryRun b n Q (State (presizeReserved (namesTested d limit)) (internEntryOffset b 21)) ->
  internEntryRun b (5+n) Q (State d (internPC b)).
Proof.
  intros Image Read Room Next. rewrite <- intern_entry_start.
  eapply (intern_entry_step b _ _ d _ _ _ (intern_entry_op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_3 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_7 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (internEntryRun b (2+n) Q (State (namesTested d limit) (internEntryOffset b 11))).
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_11 b)); [exact Image|].
  cbn [interp]. rewrite (names_enough d limit Room). cbn [All].
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_17 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma names_length_guard b n Q d len :
  InternEntryImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 2584)) = Some (U len) ->
  71 <= U len ->
  internEntryRun b n Q (State (namesCompared d len) (internEntryOffset b 35)) ->
  internEntryRun b (2+n) Q (State d (internEntryOffset b 21)).
Proof.
  intros Image Read Enough Next.
  assert (Pass : test CB (status (namesCompared d len)) = false).
  { unfold namesCompared. cbn [setFlags status]. rewrite cmp_unsigned_below.
    apply Z.ltb_ge. exact Enough. }
  eapply (intern_entry_step b _ _ d _ _ _ (intern_entry_op_21 b)); [exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (U len). split; [exact Read|].
  rewrite W_U. cbn [readOp].
  change (internEntryRun b (Datatypes.S n) Q (State (namesCompared d len) (internEntryOffset b 29))).
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_29 b)); [exact Image|].
  cbn [interp]. rewrite Pass. exact Next.
Qed.

Lemma names_call b d (Q : state -> Prop) :
  InternEntryImage b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned (namesArguments d)) (afterRomNamesCall b)) (romNamesPC b)) ->
  internEntryRun b 6 Q (State d (internEntryOffset b 35)).
Proof.
  intros Image Fuel Owned Next.
  eapply (intern_entry_step b _ _ d _ _ _ (intern_entry_op_35 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_42 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_49 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (intern_entry_step b _ _ (namesArguments d) _ _ _ (intern_entry_op_56 b));
    [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (internEntryRun b 2 Q (State (burned (namesArguments d)) (internEntryOffset b 60))).
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_60 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs (namesArguments d) R14) =? 0) = false).
  { change ((U (regs d R14) =? 0) = false). apply Z.eqb_neq. lia. }
  rewrite NZ. cbn [All].
  eapply (intern_entry_step b _ _ _ _ _ _ (intern_entry_op_66 b)); [exact Image|].
  cbn [interp]. exact (call_write Q (burned (namesArguments d))
    (afterRomNamesCall b) (romNamesPC b) Owned Next).
Qed.

Record AtRomNames b G m s : Prop := {
  names_target : pc s = romNamesPC b;
  names_memory : MemRel G m (dmem (machine s));
  names_bounds : FrameBounds G (machine s) 0;
  names_distance : U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741704;
  names_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  names_fuel : U (regs (machine s) R14) = 4611686018427366521;
  names_return : load 8 (dmem (machine s)) (regs (machine s) RSP) =
    Some (U (afterRomNamesCall b));
  names_rdi : regs (machine s) RDI = W 0;
  names_r8 : regs (machine s) R8 = W 51;
  names_r9 : regs (machine s) R9 = W 1;
  names_code : InternEntryImage b (dmem (machine s))
}.

Lemma names_push_outside b G d q :
  FrameBounds G d 5 -> CallRoom G d -> ~ InStack G (Z.to_nat (U q)) ->
  dmem (callState (burned (namesArguments d)) (afterRomNamesCall b)) q = dmem d q.
Proof.
  intros Bounds Room Outside.
  rewrite (full_memory (call_effects (burned (namesArguments d)) (afterRomNamesCall b))).
  - reflexivity.
  - intro Hit. exact (Outside (@call_region_stack G d 5 Bounds Room _ Hit)).
Qed.

Lemma names_post b G m d :
  LayoutOk G -> FrameBounds G d 5 -> CallRoom G d -> MemRel G m (dmem d) ->
  U (regs d RSP) - Z.of_nat (stackLow G) = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> U (regs d R14) = 4611686018427366522 ->
  InternEntryImage b (dmem d) -> InternEntryOffStack b G ->
  AtRomNames b G m
    (State (callState (burned (namesArguments d)) (afterRomNamesCall b)) (romNamesPC b)).
Proof.
  intros Layout Bounds Room Memory Distance Table Fuel Image Apart.
  destruct (@physical_call_push G m (burned (namesArguments d)) 5 (afterRomNamesCall b)
    Layout Memory Bounds Room) as [Pushed Stack].
  constructor; cbn [machine pc].
  - reflexivity.
  - exact Pushed.
  - exact Stack.
  - rewrite call_stack. change (U (callSP d) - Z.of_nat (stackLow G) = 1073741704).
    rewrite (@call_sp_unsigned G d Room). lia.
  - exact Table.
  - assert (Left : U (regs (namesArguments d) R14) = 4611686018427366522) by exact Fuel.
    rewrite call_register by discriminate. rewrite burned_positive_value, Left; lia.
  - apply call_return_word.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros i x Cell.
    assert (I : (i < List.length (map B internEntryBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (names_push_outside b G d _ Bounds Room (Apart i I)) (Image i x Cell)).
Qed.

Lemma intern_entry_post b n (P Q : state -> Prop) s :
  (forall t, P t -> Q t) -> internEntryRun b n P s -> internEntryRun b n Q s.
Proof.
  intros Next. revert s. induction n as [|n IH]; intros s Run.
  - apply Next. exact Run.
  - cbn [internEntryRun] in Run |- *. eapply All_mono; [exact IH|exact Run].
Qed.
Local Opaque internEntryRun.

(** The CALL writes only the new return slot. Carry the older caller's
    stack through the dispatch along with code outside the stack. *)
Definition CallerKept (before : memory) (s : state) :=
  forall q, U (regs (machine s) RSP) + 8 <= U q -> dmem (machine s) q = before q.

Lemma pushed_caller_kept b G d :
  CallRoom G d ->
  CallerKept (dmem d)
    (State (callState (burned (namesArguments d)) (afterRomNamesCall b)) (romNamesPC b)).
Proof.
  intros Room q High. cbn [machine] in High |- *.
  rewrite call_stack in High.
  change (U (callSP d) + 8 <= U q) in High.
  rewrite (@call_sp_unsigned G d Room) in High.
  apply (@call_preserves_above G (burned (namesArguments d)) (afterRomNamesCall b) q Room).
  change (U (regs d RSP) <= U q). lia.
Qed.

Lemma enter_names b G m d :
  LayoutOk G -> FrameBounds G d 5 -> CallRoom G d -> MemRel G m (dmem d) ->
  U (regs d RSP) - Z.of_nat (stackLow G) = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> U (regs d R14) = 4611686018427366522 ->
  InternEntryImage b (dmem d) -> InternEntryOffStack b G ->
  internEntryRun b 6 (fun t => AtRomNames b G m t /\
    CallerKept (dmem d) t /\
    forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine t) q = dmem d q)
    (State d (internEntryOffset b 35)).
Proof.
  intros Layout Stack Room Memory Distance Base Fuel Image Apart.
  refine (names_call b d _ Image _ (@call_owned G m d 5 Layout Memory Stack Room) _).
  - lia.
  - split.
    + exact (names_post b G m d Layout Stack Room Memory Distance Base Fuel Image Apart).
    + split; [exact (pushed_caller_kept b G d Room)|].
      intros q Off. exact (names_push_outside b G d q Stack Room Off).
Qed.

Lemma enter_compared b G m d len :
  LayoutOk G -> FrameBounds G d 5 -> CallRoom G d -> MemRel G m (dmem d) ->
  U (regs d RSP) - Z.of_nat (stackLow G) = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> U (regs d R14) = 4611686018427366522 ->
  InternEntryImage b (dmem d) -> InternEntryOffStack b G ->
  internEntryRun b 6 (fun t => AtRomNames b G m t /\
    CallerKept (dmem d) t /\
    forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine t) q = dmem d q)
    (State (namesCompared d len) (internEntryOffset b 35)).
Proof.
  exact (enter_names b G m (namesCompared d len)).
Qed.

Local Opaque U W sub load.
Theorem first_names_call_frame b G m origin s :
  LayoutOk G -> layoutTable G = checkerTable -> AtIntern b G m origin s ->
  U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  71 <= U (AguaL.len64 m (AguaL.tier0 128)) ->
  InternEntryImage b (dmem (machine s)) -> InternEntryOffStack b G ->
  internEntryRun b 13 (fun t => AtRomNames b G m t /\
    CallerKept (dmem (machine s)) t /\
    forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine t) q = dmem (machine s) q) s.
Proof.
  intros Layout Table [Target Memory Bounds Base Fuel Ret Exact] Distance Enough Image Apart.
  destruct s as [d here]. cbn [pc] in Target. subst here.
  cbn [machine] in Memory, Bounds, Base, Fuel, Distance, Image.
  pose (limit := address (stackLow G)).
  assert (Limit : U limit = Z.of_nat (stackLow G)).
  { apply address_value. pose proof (layout_stack_order Layout).
    pose proof (layout_stack_end Layout). lia. }
  assert (Read : load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit)).
  { change (load 8 (dmem d) (descriptor d 8) = Some (U limit)).
    rewrite (@descriptor_table_cell G d 8 Base). exact (mem_limit Memory). }
  pose (Q := fun t => AtRomNames b G m t /\
    CallerKept (dmem d) t /\
    forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine t) q = dmem d q).
  apply (names_stack_guard b 8 Q d limit Image Read ltac:(lia)).
  pose (l := presizeReserved (namesTested d limit)).
  assert (Space : Z.of_nat (stackLow G) + 48 <= U (regs (namesTested d limit) RSP)).
  { change (Z.of_nat (stackLow G) + 48 <= U (regs d RSP)). lia. }
  destruct (presize_locals_bounds G (namesTested d limit) Bounds Space) as [Stack Room].
  pose (len := AguaL.len64 m (AguaL.tier0 128)).
  apply (names_length_guard b 6 Q l len Image
    (reserved_length G m l Table Memory Base) Enough).
  refine (enter_compared b G m l len Layout Stack Room Memory
    _ Base Fuel Image Apart).
  change (U (sub (regs d RSP) (W 40)) - Z.of_nat (stackLow G) = 1073741712).
  rewrite subtract_small by lia. lia.
Qed.

Theorem first_names_call b G m origin s :
  LayoutOk G -> layoutTable G = checkerTable -> AtIntern b G m origin s ->
  U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  71 <= U (AguaL.len64 m (AguaL.tier0 128)) ->
  InternEntryImage b (dmem (machine s)) -> InternEntryOffStack b G ->
  internEntryRun b 13 (AtRomNames b G m) s.
Proof.
  intros Layout Table Entry Distance Enough Image Apart.
  eapply intern_entry_post; [|exact (first_names_call_frame b G m origin s
    Layout Table Entry Distance Enough Image Apart)].
  intros t [Post _]. exact Post.
Qed.

End X64InternEntrySteps.
Print Assumptions X64InternEntrySteps.first_names_call_frame.
Print Assumptions X64InternEntrySteps.first_names_call.
