(** Compose the actual paired call and second traversal with the complete
    retained driver trace. No fresh choice stream is selected at either
    internal call. Exhaustion and source errors remain explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64AbiMemRelHidden X64InternalImage X64ExecutionBound X64NumericExecution X64MainMoves
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall
  X64DriverRomStringExit X64InternalNstr X64RomStringCallBytes X64DriverRomStringReturn
  X64NstrPush X64NstrGuard X64RomEqRun X64DriverRomEq X64DriverRomEqSlots
  X64RomVectorMemory X64RomVectorStore X64RomVectorTail X64RomVectorSource
  AguaLAbiLayout AguaLCheckerImage AguaLPhysicalLayout AguaLStatementPost AguaCheckerTable
  X64CheckerCallBytes X64DriverRomVector X64RomNamesRemaining
  X64DriverRomNamesLoop X64RomPairFrame X64RomPairCall X64RomPairRun.
Import X64Words X64 X64SetupStoreBytes X64TextImage X64AbiMemRelHidden X64InternalImage
  X64ExecutionBound X64NumericExecution X64MainMoves X64DriverNanonMiss X64DriverRomChild
  X64DriverRomBlock X64DriverRomStringCall X64DriverRomStringExit X64InternalNstr
  X64RomStringCallBytes X64DriverRomStringReturn X64NstrPush X64NstrGuard X64RomEqRun
  X64DriverRomEq X64DriverRomEqSlots X64RomVectorMemory X64RomVectorStore
  X64RomVectorTail X64RomVectorSource AguaLAbiLayout AguaLCheckerImage
  AguaLPhysicalLayout AguaLStatementPost X64CheckerCallBytes X64DriverRomVector X64RomNamesRemaining
  X64DriverRomNamesLoop X64RomPairFrame X64RomPairCall X64RomPairRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomPair.
Local Opaque checkerTable checkerText nstrPushed.

Definition Paired b G input pins y bits prefix u rest :=
  exists h ticks s last,
    SourcePair input pins (machine u) h /\
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix + ticks) y bits = Some (s,last) /\
    ((ticks = 6%nat /\ SecondZero b G h (machine u) s) \/
     (ticks = 7%nat /\ SecondEntry b G h (machine u) s /\
       exists bound steps final remaining,
         (forall choices, exists n finish tail, (n <= bound)%nat /\
           SecondRun b G input pins h (machine u) s n choices finish tail) /\
         (steps <= bound)%nat /\
         SecondRun b G input pins h (machine u) s steps last final remaining /\
         drive numericExecute (ticks + steps) u rest = Some (final,remaining) /\
         drive numericExecute (prefix + ticks + steps) y bits = Some (final,remaining))).

Lemma after_first b G input pins y bits prefix z u rest :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable ->
  LayoutApart (checkerImage b) G -> 0 <= b -> 2633170 + b < wordModulus ->
  drive numericExecute prefix y bits = Some (u,rest) ->
  RemainingExit b G (nstrPushed input pins) z u ->
  Success b G (nstrPushed input pins) z u ->
  Paired b G input pins y bits prefix u rest.
Proof.
  intros Layout Size Table Apart Low High Prior [Image _ _ _]
    [PC [Post [Space [Base [Fuel [h [events [Mem [Walk [Original Events]]]]]]]]]].
  pose proof (pair_source input pins (machine u) h Walk Original) as Source.
  destruct (transfer b G h u Layout Size Apart Low High PC Mem Image Space Base rest)
    as [ticks [s [last [Trace Branch]]]].
  pose proof (drive_more numericExecute prefix ticks y bits u rest s last Prior Trace) as Whole.
  exists h,ticks,s,last. split; [exact Source|]. split; [exact Trace|]. split; [exact Whole|].
  destruct Branch as [Zero|[Ticks Entry]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Entry|].
    destruct (run_second b G input pins h (machine u) s
      Low High Layout Table Apart Fuel Source Entry) as [limit Run].
    destruct (Run last) as [steps [final [remaining [Fits ProofRun]]]].
    exists limit,steps,final,remaining. split; [exact Run|]. split; [exact Fits|].
    split; [exact ProofRun|]. split.
    + exact (drive_more numericExecute ticks steps u rest s last final remaining
        Trace (proj1 ProofRun)).
    + exact (drive_more numericExecute (prefix + ticks)%nat steps y bits s last
        final remaining Whole (proj1 ProofRun)).
Qed.

Definition BothTraversals b G input pins d ticks z last prefix y bits :=
  let m := nstrPushed input pins in
  Remaining b G m d ticks z /\
  ((ticks = 7%nat /\ U (regs d R14) = 0 /\ pc z = exhaustedPC b) \/
   (ticks = 9%nat /\ 0 < U (regs d R14) /\
    exists steps u rest,
      drive numericExecute steps z last = Some (u,rest) /\
      drive numericExecute (prefix + steps) y bits = Some (u,rest) /\
      RemainingExit b G m z u /\
      ((Success b G m z u /\ Paired b G input pins y bits (prefix + steps)%nat u rest)
       \/ Stopped b G m z u))).

Lemma extend_first b G input pins d ticks z last prefix y bits :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable ->
  LayoutApart (checkerImage b) G -> 0 <= b -> 2633170 + b < wordModulus ->
  Continued b G (nstrPushed input pins) d ticks z last prefix y bits ->
  BothTraversals b G input pins d ticks z last prefix y bits.
Proof.
  intros Layout Size Table Apart Low High [AllRest Cases].
  split; [exact AllRest|].
  destruct Cases as [Zero|[Ticks [Pos [steps [u [rest [Drive [Whole [Exit Result]]]]]]]]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Pos|]. exists steps,u,rest.
    split; [exact Drive|]. split; [exact Whole|]. split; [exact Exit|].
    destruct Result as [OK|Stop].
    + left. split; [exact OK|].
      exact (after_first b G input pins y bits (prefix+steps)%nat z u rest
        Layout Size Table Apart Low High Whole Exit OK).
    + right. exact Stop.
Qed.

Definition PairedTrace b G input pins y :=
  forall bits, exists w r t v mid next n final rest,
    NumericStringCall b G input pins w r t y bits v mid /\
    drive numericExecute 5 v mid = Some (afterGuard b G v,next) /\
    drive numericExecute 245 y bits = Some (afterGuard b G v,next) /\
    GuardResult b G input pins v (afterGuard b G v) /\
    drive numericExecute n (afterGuard b G v) next = Some (final,rest) /\
    drive numericExecute (245 + n) y bits = Some (final,rest) /\
    NstrExit b G input pins v final /\ NstrResult b G input pins v final /\
    ((GPost G (frameTop (machine v) 0) (machine v) (machine final) /\
      pc final = W (b + 1763538)) \/
     (pc final = returnPC b /\
      exists out remaining s more ticks z last,
        drive numericExecute 11 final rest = Some (out,remaining) /\
        drive numericExecute (245 + n + 11) y bits = Some (out,remaining) /\
        RomEqResult b G (nstrPushed input pins) v out /\
        drive numericExecute 8 out remaining = Some (s,more) /\
        drive numericExecute (245 + n + 11 + 8) y bits = Some (s,more) /\
        Stored b G (nstrPushed input pins) (machine out) s /\
        drive numericExecute ticks s more = Some (z,last) /\
        drive numericExecute (8 + ticks) out remaining = Some (z,last) /\
        drive numericExecute (245 + n + 11 + 8 + ticks) y bits = Some (z,last) /\
        TailResult b G (nstrPushed input pins) (machine out) ticks z /\
        VectorSource (nstrPushed input pins) out z /\
        BothTraversals b G input pins (machine out) ticks z last
          (245 + n + 11 + 8 + ticks)%nat y bits)).

Lemma paired_trace b G input pins y :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  LoopTrace b G input pins y -> PairedTrace b G input pins y.
Proof.
  intros Layout Size Table Apart Low High Run bits.
  destruct (Run bits) as [w [r [t [v [mid [next [n [final [rest
    [Call [Head [Prefix [Guard [Suffix [Whole [Exit [Result Cases]]]]]]]]]]]]]]]]].
  exists w,r,t,v,mid,next,n,final,rest.
  split; [exact Call|]. split; [exact Head|]. split; [exact Prefix|].
  split; [exact Guard|]. split; [exact Suffix|]. split; [exact Whole|].
  split; [exact Exit|]. split; [exact Result|].
  destruct Cases as [Exhausted|[PC SuccessPath]].
  - left. exact Exhausted.
  - right. split; [exact PC|].
    destruct SuccessPath as (out & remaining & s & more & ticks & z & last &
      Return & Prior & Eq & Write & ToWrite & Store & Jump & SuffixRun & Complete & Tail & Source & First).
    exists out,remaining,s,more,ticks,z,last.
    split; [exact Return|]. split; [exact Prior|]. split; [exact Eq|].
    split; [exact Write|]. split; [exact ToWrite|]. split; [exact Store|].
    split; [exact Jump|]. split; [exact SuffixRun|]. split; [exact Complete|].
    split; [exact Tail|]. split; [exact Source|].
    exact (extend_first b G input pins (machine out) ticks z last (245+n+11+8+ticks)%nat
      y bits Layout Size Table Apart Low High First).
Qed.

Theorem mapped_rom_pair b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (PairedTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_names_loop b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Before.
  pose proof (reader_context Inputs) as Ctx.
  pose proof (reader_image_apart b d target base size ip pp sp input pins extra
    Inputs (text_apart _ _ _ _ _ _ _ _ _ Separate)) as Safe.
  eapply (map_miss b d G base size sp input pins); [|exact Before].
  intros w r t x y _ _ _ _ _ Previous.
  exact (paired_trace b G input pins y (ctx_layout _ _ _ _ _ _ _ _ _ Ctx)
    (abi_stack_size checkerTable base ip (List.length input) pp (List.length pins))
    (ctx_table _ _ _ _ _ _ _ _ _ Ctx) Safe Low High Previous).
Qed.

End X64DriverRomPair.
Print Assumptions X64DriverRomPair.after_first X64DriverRomPair.extend_first
  X64DriverRomPair.paired_trace X64DriverRomPair.mapped_rom_pair.
