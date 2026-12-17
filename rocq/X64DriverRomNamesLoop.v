(** The 50-name recursive suffix starts on the exact stream returned
    by the first vector tail. Keep its full execution from the root
    as well as the uniform bound for any stream at the loop header. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64AbiMemRelHidden X64InternalImage X64ExecutionBound X64NumericExecution X64MainMoves
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall
  X64DriverRomStringExit X64InternalNstr X64RomStringCallBytes X64DriverRomStringReturn
  X64NstrPush X64NstrGuard X64RomEqRun X64DriverRomEq X64DriverRomEqSlots
  X64RomVectorMemory X64RomVectorStore X64RomVectorTail X64RomVectorSource
  AguaLAbiLayout AguaLCheckerImage AguaLPhysicalLayout AguaLStatementPost AguaCheckerTable
  X64CheckerCallBytes X64DriverRomVector X64RomNamesRemaining.
Import X64Words X64 X64SetupStoreBytes X64TextImage X64AbiMemRelHidden X64InternalImage
  X64ExecutionBound X64NumericExecution X64MainMoves X64DriverNanonMiss X64DriverRomChild
  X64DriverRomBlock X64DriverRomStringCall X64DriverRomStringExit X64InternalNstr
  X64RomStringCallBytes X64DriverRomStringReturn X64NstrPush X64NstrGuard X64RomEqRun
  X64DriverRomEq X64DriverRomEqSlots X64RomVectorMemory X64RomVectorStore
  X64RomVectorTail X64RomVectorSource AguaLAbiLayout AguaLCheckerImage
  AguaLPhysicalLayout AguaLStatementPost X64CheckerCallBytes X64DriverRomVector X64RomNamesRemaining.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomNamesLoop.
Local Opaque checkerTable checkerText nstrPushed.

Definition Continued b G m d ticks z last prefix y bits :=
  Remaining b G m d ticks z /\
  ((ticks = 7%nat /\ U (regs d R14) = 0 /\ pc z = exhaustedPC b) \/
   (ticks = 9%nat /\ 0 < U (regs d R14) /\
    exists steps final rest,
      drive numericExecute steps z last = Some (final,rest) /\
      drive numericExecute (prefix + steps) y bits = Some (final,rest) /\
      RemainingExit b G m z final /\ (Success b G m z final \/ Stopped b G m z final))).

Lemma continue_names b G m d ticks z last prefix y bits :
  drive numericExecute prefix y bits = Some (z,last) ->
  Remaining b G m d ticks z -> Continued b G m d ticks z last prefix y bits.
Proof.
  intros Prefix Cases. split; [exact Cases|].
  destruct Cases as [Stop|[Ticks [Pos [Fuel [bound Run]]]]].
  - left. exact Stop.
  - right. split; [exact Ticks|]. split; [exact Pos|].
    destruct (Run last) as [steps [final [rest [Within [Drive [Exit Branch]]]]]].
    exists steps,final,rest. split; [exact Drive|]. split.
    + exact (drive_more numericExecute prefix steps y bits z last final rest Prefix Drive).
    + exact (conj Exit Branch).
Qed.

Definition LoopTrace b G input pins y :=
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
        Continued b G (nstrPushed input pins) (machine out) ticks z last
          (245 + n + 11 + 8 + ticks)%nat y bits)).

Lemma names_trace b G input pins y :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  VectorTrace b G input pins y -> LoopTrace b G input pins y.
Proof.
  intros Layout Table Apart Low High Run bits.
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
      Return & Prior & Eq & Write & ToWrite & Store & Jump & SuffixRun & Complete & Tail & Source).
    exists out,remaining,s,more,ticks,z,last.
    split; [exact Return|]. split; [exact Prior|]. split; [exact Eq|].
    split; [exact Write|]. split; [exact ToWrite|]. split; [exact Store|].
    split; [exact Jump|]. split; [exact SuffixRun|]. split; [exact Complete|].
    split; [exact Tail|]. split; [exact Source|].
    exact (continue_names b G (nstrPushed input pins) (machine out) ticks z last
      (245+n+11+8+ticks)%nat y bits Complete
      (run_remaining b G (nstrPushed input pins) v out ticks z Low High Layout Table Apart Eq Tail)).
Qed.

Theorem mapped_names_loop b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (LoopTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_vector_store b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Before.
  pose proof (reader_context Inputs) as Ctx.
  pose proof (reader_image_apart b d target base size ip pp sp input pins extra
    Inputs (text_apart _ _ _ _ _ _ _ _ _ Separate)) as Safe.
  eapply (map_miss b d G base size sp input pins); [|exact Before].
  intros w r t x y _ _ _ _ _ Previous.
  exact (names_trace b G input pins y (ctx_layout _ _ _ _ _ _ _ _ _ Ctx)
    (ctx_table _ _ _ _ _ _ _ _ _ Ctx) Safe Low High Previous).
Qed.

End X64DriverRomNamesLoop.
Print Assumptions X64DriverRomNamesLoop.continue_names X64DriverRomNamesLoop.names_trace
  X64DriverRomNamesLoop.mapped_names_loop.
