(** The check_a spill and CALL, followed by the first thirteen
    instructions of intern_reserved_pins. The room, table extent, and
    fuel tests are discharged on the actual frame. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64FullFrame X64CallHoare X64CompilerBin X64SetupStoreBytes
  X64CheckerCallBytes X64CheckAPinBytes X64CheckAPinStart X64PinLoopExit
  X64PresizeFrame X64InternCallBytes X64InternEntryBytes X64InternEntrySteps
  X64InternNumericBytes
  AguaL AguaLCompilerLeaf AguaLCompilerFuel AguaLTable AguaLTableFacts AguaLHeapView
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLStatementPost
  AguaLPhysicalFrame AguaLStackOwnership AguaLPhysicalCallPush AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames X64FullFrame
  X64CallHoare X64CompilerBin X64SetupStoreBytes X64CheckerCallBytes
  X64CheckAPinBytes X64CheckAPinStart X64PinLoopExit X64PresizeFrame
  X64InternCallBytes X64InternEntryBytes X64InternEntrySteps X64InternNumericBytes
  AguaLCompilerLeaf AguaLCompilerFuel
  AguaLTable AguaLTableFacts AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InternNumericSteps.

Lemma paired_intern_final_call b d (Q : state -> Prop) :
  PinFits b -> InternImage b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned d) (afterInternCall b)) (internPC b)) ->
  InternPath b 3 Q (State d (internOffset b 5)).
Proof.
  intros Fits Image Fuel Owned Next.
  eapply (intern_pair_step b _ _ d _ _ _ (intern_code_5 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (InternPath b 2 Q (State (burned d) (internOffset b 9))).
  eapply (intern_pair_step b _ _ _ _ _ _ (intern_code_9 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (intern_pair_step b _ _ _ _ _ _ (intern_code_15 b)); [exact Fits|exact Image|].
  cbn [interp]. exact (call_write Q (burned d) (afterInternCall b) (internPC b) Owned Next).
Qed.

Theorem paired_intern_call_steps b G m d :
  PinFits b -> LayoutOk G -> FrameBounds G d 7 -> CallRoom G d -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  U (regs d R14) = 4611686018427366523 ->
  InternOffStack b G -> InternImage b (dmem d) ->
  InternPath b 4 (AtIntern b G m d) (State d (afterPresizeCall b)).
Proof.
  intros Fits Layout Bounds Room Memory Table Fuel Apart Image.
  destruct (intern_spill b G m d Layout Bounds Memory Apart Image) as [Owned [Post Code]].
  rewrite <- intern_start.
  eapply (intern_pair_step b _ _ d _ _ _ (intern_code_0 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite pin_sp16.
  apply writeMem_wp. split; [exact Owned|].
  apply (paired_intern_final_call b (internSpill d) (AtIntern b G m d) Fits).
  - exact Code.
  - change (0 < U (regs d R14)). lia.
  - exact (@call_owned G m (internSpill d) 7 Layout Post Bounds Room).
  - assert (B : FrameBounds G (burned (internSpill d)) 7).
    { unfold FrameBounds, frameTop. rewrite burned_frame by discriminate. exact Bounds. }
    assert (R : CallRoom G (burned (internSpill d))).
    { unfold CallRoom. rewrite burned_frame by discriminate. exact Room. }
    destruct (@physical_call_push G m (burned (internSpill d)) 7 (afterInternCall b)
      Layout Post B R) as [Pushed Stack].
    constructor; cbn [machine pc].
    + reflexivity.
    + exact Pushed.
    + exact Stack.
    + rewrite call_register, burned_frame by discriminate. exact Table.
    + assert (Left : U (regs (internSpill d) R14) = 4611686018427366523) by exact Fuel.
      rewrite call_register by discriminate. rewrite burned_positive_value, Left; lia.
    + apply call_return_word.
    + reflexivity.
Qed.

Lemma paired_names_stack_guard b n Q d limit :
  InternEntryFits b -> InternEntryImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 48 <= U (regs d RSP) ->
  InternEntryPath b n Q (State (presizeReserved (namesTested d limit)) (internEntryOffset b 21)) ->
  InternEntryPath b (5+n) Q (State d (internPC b)).
Proof.
  intros Fits Image Read Room Next. rewrite <- intern_entry_start.
  eapply (intern_entry_pair_step b _ _ d _ _ _ (intern_entry_code_0 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_3 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_7 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (InternEntryPath b (2+n) Q (State (namesTested d limit) (internEntryOffset b 11))).
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_11 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite (names_enough d limit Room). cbn [All].
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_17 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma paired_names_length_guard b n Q d len :
  InternEntryFits b -> InternEntryImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 2584)) = Some (U len) ->
  71 <= U len ->
  InternEntryPath b n Q (State (namesCompared d len) (internEntryOffset b 35)) ->
  InternEntryPath b (2+n) Q (State d (internEntryOffset b 21)).
Proof.
  intros Fits Image Read Enough Next.
  assert (Pass : test CB (status (namesCompared d len)) = false).
  { unfold namesCompared. cbn [setFlags status]. rewrite cmp_unsigned_below.
    apply Z.ltb_ge. exact Enough. }
  eapply (intern_entry_pair_step b _ _ d _ _ _ (intern_entry_code_21 b)); [exact Fits|exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (U len). split; [exact Read|].
  rewrite W_U. cbn [readOp].
  change (InternEntryPath b (Datatypes.S n) Q (State (namesCompared d len) (internEntryOffset b 29))).
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_29 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite Pass. exact Next.
Qed.

Lemma paired_names_call b d (Q : state -> Prop) :
  InternEntryFits b -> InternEntryImage b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned (namesArguments d)) (afterRomNamesCall b)) (romNamesPC b)) ->
  InternEntryPath b 6 Q (State d (internEntryOffset b 35)).
Proof.
  intros Fits Image Fuel Owned Next.
  eapply (intern_entry_pair_step b _ _ d _ _ _ (intern_entry_code_35 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_42 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_49 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (intern_entry_pair_step b _ _ (namesArguments d) _ _ _ (intern_entry_code_56 b));
    [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (InternEntryPath b 2 Q (State (burned (namesArguments d)) (internEntryOffset b 60))).
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_60 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs (namesArguments d) R14) =? 0) = false).
  { change ((U (regs d R14) =? 0) = false). apply Z.eqb_neq. lia. }
  rewrite NZ. cbn [All].
  eapply (intern_entry_pair_step b _ _ _ _ _ _ (intern_entry_code_66 b)); [exact Fits|exact Image|].
  cbn [interp]. exact (call_write Q (burned (namesArguments d))
    (afterRomNamesCall b) (romNamesPC b) Owned Next).
Qed.

Lemma paired_enter_names b G m d :
  InternEntryFits b -> LayoutOk G -> FrameBounds G d 5 -> CallRoom G d -> MemRel G m (dmem d) ->
  U (regs d RSP) - Z.of_nat (stackLow G) = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> U (regs d R14) = 4611686018427366522 ->
  InternEntryImage b (dmem d) -> InternEntryOffStack b G ->
  InternEntryPath b 6 (fun t => AtRomNames b G m t /\
    CallerKept (dmem d) t /\
    forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine t) q = dmem d q)
    (State d (internEntryOffset b 35)).
Proof.
  intros Fits Layout Stack Room Memory Distance Base Fuel Image Apart.
  refine (paired_names_call b d _ Fits Image _ (@call_owned G m d 5 Layout Memory Stack Room) _).
  - lia.
  - split.
    + exact (names_post b G m d Layout Stack Room Memory Distance Base Fuel Image Apart).
    + split; [exact (pushed_caller_kept b G d Room)|].
      intros q Off. exact (names_push_outside b G d q Stack Room Off).
Qed.

Lemma paired_enter_compared b G m d len :
  InternEntryFits b -> LayoutOk G -> FrameBounds G d 5 -> CallRoom G d -> MemRel G m (dmem d) ->
  U (regs d RSP) - Z.of_nat (stackLow G) = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> U (regs d R14) = 4611686018427366522 ->
  InternEntryImage b (dmem d) -> InternEntryOffStack b G ->
  InternEntryPath b 6 (fun t => AtRomNames b G m t /\
    CallerKept (dmem d) t /\
    forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine t) q = dmem d q)
    (State (namesCompared d len) (internEntryOffset b 35)).
Proof.
  exact (paired_enter_names b G m (namesCompared d len)).
Qed.

Local Opaque U W sub load.
Theorem paired_first_names_call_frame b G m origin s :
  InternEntryFits b -> LayoutOk G -> layoutTable G = checkerTable -> AtIntern b G m origin s ->
  U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  71 <= U (AguaL.len64 m (AguaL.tier0 128)) ->
  InternEntryImage b (dmem (machine s)) -> InternEntryOffStack b G ->
  InternEntryPath b 13 (fun t => AtRomNames b G m t /\
    CallerKept (dmem (machine s)) t /\
    forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine t) q = dmem (machine s) q) s.
Proof.
  intros Fits Layout Table [Target Memory Bounds Base Fuel Ret Exact] Distance Enough Image Apart.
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
  apply (paired_names_stack_guard b 8 Q d limit Fits Image Read ltac:(lia)).
  pose (l := presizeReserved (namesTested d limit)).
  assert (Space : Z.of_nat (stackLow G) + 48 <= U (regs (namesTested d limit) RSP)).
  { change (Z.of_nat (stackLow G) + 48 <= U (regs d RSP)). lia. }
  destruct (presize_locals_bounds G (namesTested d limit) Bounds Space) as [Stack Room].
  pose (len := AguaL.len64 m (AguaL.tier0 128)).
  apply (paired_names_length_guard b 6 Q l len Fits Image
    (reserved_length G m l Table Memory Base) Enough).
  refine (paired_enter_compared b G m l len Fits Layout Stack Room Memory
    _ Base Fuel Image Apart).
  change (U (sub (regs d RSP) (W 40)) - Z.of_nat (stackLow G) = 1073741712).
  rewrite subtract_small by lia. lia.
Qed.

End X64InternNumericSteps.
