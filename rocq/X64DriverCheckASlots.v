(** Same driver inputs and numeric trace through the reserved return,
    now exposing both live words needed by the check_a suffix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64CheckerCallBytes X64InternCallBytes
  X64InternNanonHead X64RomNamesHead X64RomStringCallBytes X64InternalNstr
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall
  X64DriverRomStringExit X64DriverRomStringReturn X64NstrPush X64NstrGuard X64RomEqRun
  X64RomVectorMemory X64RomVectorStore X64RomVectorTail X64RomVectorSource
  X64RomNamesRemaining X64RomPairFrame X64DriverRomPair X64DriverRomLs X64ReservedTrace
  X64RomReturnStart X64RomReturnOrigin X64RomReturnVector X64RomReturnPair
  X64CheckAOuter X64CheckAPrefix X64CheckAPresize X64CheckAOrigin X64CheckAVector
  X64CheckACalls X64CheckAPair
  AguaLAbiLayout AguaLCheckerImage AguaLPhysicalLayout AguaLStatementPost
  AguaLInitialReaderAbi AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64CheckerCallBytes X64InternCallBytes
  X64InternNanonHead X64RomNamesHead X64RomStringCallBytes X64InternalNstr
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall
  X64DriverRomStringExit X64DriverRomStringReturn X64NstrPush X64NstrGuard X64RomEqRun
  X64RomVectorMemory X64RomVectorStore X64RomVectorTail X64RomVectorSource
  X64RomNamesRemaining X64RomPairFrame X64DriverRomPair X64DriverRomLs X64ReservedTrace
  X64RomReturnStart X64RomReturnOrigin X64RomReturnVector X64RomReturnPair
  X64CheckAOuter X64CheckAPrefix X64CheckAPresize X64CheckAOrigin X64CheckAVector
  X64CheckACalls X64CheckAPair
  AguaLAbiLayout AguaLCheckerImage AguaLPhysicalLayout AguaLStatementPost
  AguaLInitialReaderAbi.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverCheckASlots.
Local Opaque drive numericExecute checkerText checkerTable nstrPushed.

Definition NamesContinued b G input pins d ticks z last prefix y bits :=
  let m := nstrPushed input pins in
  Remaining b G m d ticks z /\
  ((ticks = 7%nat /\ U (regs d R14) = 0 /\ pc z = exhaustedPC b) \/
   (ticks = 9%nat /\ 0 < U (regs d R14) /\
    NameSlot (machine z) 6 (afterInternCall b) /\
    exists steps u rest,
      drive numericExecute steps z last = Some (u,rest) /\
      drive numericExecute (prefix + steps) y bits = Some (u,rest) /\
      RemainingExit b G m z u /\
      ((Success b G m z u /\ NameSlot (machine u) 5 (afterInternCall b) /\
        X64CheckAPair.PairContinued b G input pins y bits (prefix + steps)%nat u rest) \/
       Stopped b G m z u))).

Lemma through_names b G input pins d ticks z last prefix y bits :
  Setup b G -> ContinueList b G input pins y ->
  (ticks = 9%nat -> NameSlot (machine z) 6 (afterInternCall b) /\ Slots b G (machine z)) ->
  BothTraversals b G input pins d ticks z last prefix y bits ->
  NamesContinued b G input pins d ticks z last prefix y bits.
Proof.
  intros SetupOk Continue Saved [RemainingRun Cases].
  split; [exact RemainingRun|].
  destruct Cases as [Zero|[Ticks [Pos More]]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Pos|].
    destruct (Saved Ticks) as [Old Outer]. split; [exact Old|].
    destruct More as (steps & u & rest & Run & Prior & Exit & Branch).
    exists steps,u,rest. split; [exact Run|]. split; [exact Prior|]. split; [exact Exit|].
    destruct Branch as [[OK Pair]|Stop].
    + left. split; [exact OK|].
      destruct (first_saved _ _ _ _ _ SetupOk Old OK) as [Slot Bound].
      split; [exact Slot|].
      pose proof (proj1 (proj2 OK)) as Post.
      pose proof (proj1 (proj2 (proj2 OK))) as Dist.
      pose proof (X64CheckACalls.after_return _ _ _ _ SetupOk Outer Post Dist) as Live.
      exact (X64CheckAPair.through_pair b G input pins y bits (prefix+steps)%nat u rest
        SetupOk Continue Dist Live Slot Bound Pair).
    + right. exact Stop.
Qed.

Definition ToReservedReturn b G input pins y :=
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
        ReturnWord b G (machine out) /\
        drive numericExecute 8 out remaining = Some (s,more) /\
        drive numericExecute (245 + n + 11 + 8) y bits = Some (s,more) /\
        Stored b G (nstrPushed input pins) (machine out) s /\
        drive numericExecute ticks s more = Some (z,last) /\
        drive numericExecute (8 + ticks) out remaining = Some (z,last) /\
        drive numericExecute (245 + n + 11 + 8 + ticks) y bits = Some (z,last) /\
        TailResult b G (nstrPushed input pins) (machine out) ticks z /\
        VectorSource (nstrPushed input pins) out z /\
        NamesContinued b G input pins (machine out) ticks z last
          (245 + n + 11 + 8 + ticks)%nat y bits)).

Lemma after_miss b G input pins y :
  Setup b G -> InternNanonOffStack b G -> OuterAtMiss b G input pins y ->
  PairedTrace b G input pins y -> ContinueList b G input pins y ->
  ToReservedReturn b G input pins y.
Proof.
  intros SetupOk Off Saved Run Continue bits.
  destruct (Run bits) as (w & r & t & v & mid & next & n & final & rest &
    Call & Head & Prefix & Guard & Suffix & Whole & Exit & Result & Cases).
  exists w,r,t,v,mid,next,n,final,rest.
  split; [exact Call|]. split; [exact Head|]. split; [exact Prefix|].
  split; [exact Guard|]. split; [exact Suffix|]. split; [exact Whole|].
  split; [exact Exit|]. split; [exact Result|].
  destruct Cases as [Exhausted|[PC SuccessPath]].
  - left. exact Exhausted.
  - right. split; [exact PC|].
    destruct SuccessPath as (out & remaining & s & more & ticks & z & last &
      Return & Prior & Eq & Write & ToWrite & Store & Jump & SuffixRun & Complete &
      Tail & Source & First).
    destruct (suffix_words b G input pins w r t y bits v mid (nstrPushed input pins) out
      SetupOk Off (saved_return _ _ _ _ _ Saved) Call Eq) as [Locals Old].
    pose proof (proj2 (outer_words b G input pins w r t y bits v mid (nstrPushed input pins) out
      SetupOk Off Saved Call Eq)) as Outer.
    exists out,remaining,s,more,ticks,z,last.
    split; [exact Return|]. split; [exact Prior|]. split; [exact Eq|]. split; [exact Old|].
    split; [exact Write|]. split; [exact ToWrite|]. split; [exact Store|].
    split; [exact Jump|]. split; [exact SuffixRun|]. split; [exact Complete|].
    split; [exact Tail|]. split; [exact Source|].
    refine (through_names b G input pins (machine out) ticks z last
      (245+n+11+8+ticks)%nat y bits SetupOk Continue _ First).
    intro Nine. subst ticks.
    split.
    + exact (after_vector b G (nstrPushed input pins) v out remaining s more z last
        SetupOk (first_room input pins) Eq Locals Old Write Store Jump Tail).
    + exact (after_outer_vector b G (nstrPushed input pins) v out remaining s more z last
        SetupOk (first_room input pins) Eq Locals Outer Write Store Jump Tail).
Qed.

Theorem mapped_reserved b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  ThroughMiss b d G base size sp input pins (fun y =>
    PairedTrace b G input pins y /\ ContinueList b G input pins y /\
    ToReservedReturn b G input pins y).
Proof.
  intros Inputs Low High Bytes Separate G.
  destruct (mapped_list b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as [Source Before].
  split; [exact Source|].
  pose proof (reader_context Inputs) as Ctx.
  pose proof (reader_image_apart b d target base size ip pp sp input pins extra
    Inputs (text_apart _ _ _ _ _ _ _ _ _ Separate)) as Apart.
  pose proof (measured b d target base size ip pp sp input pins extra Inputs Low High) as Measure.
  pose proof (measured_slots b d target base size ip pp sp input pins extra Inputs Low High) as Extra.
  assert (SetupOk : Setup b G).
  { constructor.
    - exact (ctx_layout _ _ _ _ _ _ _ _ _ Ctx).
    - exact (abi_stack_size checkerTable base ip (List.length input) pp (List.length pins)).
    - exact (ctx_table _ _ _ _ _ _ _ _ _ Ctx).
    - exact Apart.
    - exact Low.
    - exact High. }
  assert (Off : InternNanonOffStack b G).
  { unfold ReaderInputs in Inputs.
    destruct Inputs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Place & _).
    intros i I. exact (ctx_off _ _ _ _ _ _ _ _ _ Ctx _ (Place i I)). }
  pose proof (keep_slots b d G base size sp input pins
    (fun y => PairedTrace b G input pins y /\ ContinueList b G input pins y)
    (su_layout _ _ SetupOk) (su_size _ _ SetupOk)
    (abi_headers base ip (List.length input) pp (List.length pins)) Measure Extra Before) as Run.
  eapply (map_miss b d G base size sp input pins); [|exact Run].
  intros w r t x y _ _ _ _ _ [Saved [Pair Continue]].
  split; [exact Pair|]. split; [exact Continue|].
  exact (after_miss b G input pins y SetupOk Off Saved Pair Continue).
Qed.
End X64DriverCheckASlots.
