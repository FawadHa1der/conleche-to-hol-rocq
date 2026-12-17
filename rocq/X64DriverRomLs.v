(** Keep the actual prefix and its remaining choice stream. After a
    successful second traversal, the spilled cursor is the old RAX.
    The vector bound follows from the ABI size at the first stored name. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64InternalImage X64AbiMemRelHidden X64ExecutionBound X64NumericExecution X64MainMoves
  X64DriverNanonMiss X64DriverRomChild X64DriverRomStringExit X64DriverRomBlock X64DriverRomPair X64DriverInitialReader
  X64NstrPush X64RomVectorMemory X64RomNamesLoop X64RomNamesRemaining
  X64RomPairFrame X64RomPairCall X64RomPairRun X64RomLsFrame X64RomLsCall X64RomLsRun X64RomLsRestore
  AguaL AguaLAbiLayout AguaLCheckerImage AguaLCheckLoadedNames AguaLCheckLoadedPresize
  AguaLInitialReaderAbi AguaLReservedTail AguaLBceState AguaLAbiBinaryValues
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost
  AguaCheckerTable AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64SetupStoreBytes X64TextImage X64InternalImage
  X64AbiMemRelHidden X64ExecutionBound X64NumericExecution X64MainMoves
  X64DriverNanonMiss X64DriverRomChild X64DriverRomStringExit X64DriverRomBlock X64DriverRomPair X64DriverInitialReader
  X64NstrPush X64RomVectorMemory X64RomNamesLoop X64RomNamesRemaining
  X64RomPairFrame X64RomPairCall X64RomPairRun X64RomLsFrame X64RomLsCall X64RomLsRun X64RomLsRestore
  AguaLAbiLayout AguaLCheckerImage AguaLCheckLoadedNames AguaLCheckLoadedPresize
  AguaLInitialReaderAbi AguaLReservedTail AguaLBceState AguaLAbiBinaryValues
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomLs.
Local Opaque checkerTable checkerText abiFuelM presized AguaCheckerInlinedProgram
  nstrPushed drive numericExecute AguaL.run.

Definition fullCall input pins :=
  AguaL.run AguaCheckerInlinedProgram (Datatypes.S secondDepth)
    "intern_reserved_pins" [] (presized input pins).

Lemma vector_room input pins : room (vectorHeap (nstrPushed input pins)).
Proof.
  unfold room, vectorHeap, vectorStore.
  rewrite size_set64, vector_size. vm_compute. reflexivity.
Qed.

Theorem returned_tail input pins d h x t :
  InitialSource input pins -> SourcePair input pins d h ->
  secondWalk d h = AguaL.Ok (x,t) ->
  room t /\ fullCall input pins = tailRun secondDepth t /\
    fullCall input pins = reservedRun secondDepth t.
Proof.
  intros Source Pair Walk.
  pose proof (paired_source _ _ _ _ Source Pair) as Call.
  rewrite Walk, finish_pair in Call.
  assert (Room : room t).
  { apply (room_walk secondDepth (regs d RAX) (W 16) (W 55) h x t Walk).
    apply (room_walk abiFuelM (W 12) (W 50) (W 2)
      (vectorHeap (nstrPushed input pins)) (regs d RAX) h (proj1 Pair)).
    exact (vector_room input pins). }
  split; [exact Room|]. split; [exact Call|].
  exact (eq_trans Call (reserved_room secondDepth t Room)).
Qed.

Lemma list_failed input pins t e :
  fullCall input pins = tailRun secondDepth t ->
  lsInline t = AguaL.Error e -> fullCall input pins = AguaL.Error e.
Proof.
  intros Call Error.
  change (listCall secondDepth t = AguaL.Error e) in Error.
  rewrite Call. unfold tailRun. rewrite Error. reflexivity.
Qed.

Lemma list_value input pins t vs m :
  fullCall input pins = tailRun secondDepth t -> room t ->
  lsInline t = AguaL.Ok (vs,m) ->
  room m /\
  fullCall input pins =
    if tooLarge (hd (W 0) vs) then AguaL.Error (AguaL.Aborted (W 0))
    else afterList secondDepth (hd (W 0) vs) m.
Proof.
  intros Call Room Value. split.
  - exact (room_call secondDepth "intern_ls" [W 0;W 0] t vs m Value Room).
  - change (listCall secondDepth t = AguaL.Ok (vs,m)) in Value.
    rewrite Call. unfold tailRun. rewrite Value. reflexivity.
Qed.

Definition ListTrace b G input pins y bits prefix u rest h d :=
  exists t ticks s last,
    secondWalk d h = AguaL.Ok (regs (machine u) RAX,t) /\
    room t /\ fullCall input pins = tailRun secondDepth t /\
    fullCall input pins = reservedRun secondDepth t /\
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix + ticks) y bits = Some (s,last) /\
    ((ticks = 5%nat /\ LsZero b G t (machine u) s) \/
     (ticks = 6%nat /\ LsEntry b G t (machine u) s /\
       exists limit steps final remaining,
         (forall choices, exists n finish tail, (n <= limit)%nat /\
           drive numericExecute n s choices = Some (finish,tail) /\
           LsExit b G t s finish) /\
         (steps <= limit)%nat /\
         drive numericExecute steps s last = Some (final,remaining) /\
         drive numericExecute (ticks + steps) u rest = Some (final,remaining) /\
         drive numericExecute (prefix + ticks + steps) y bits = Some (final,remaining) /\
         LsExit b G t s final /\ LsOutcome b G t s final /\
         (TPost G 0 (machine s) (machine final) ->
          LsRestored G (machine u) (machine final)))).

Definition ContinueList b G input pins y :=
  forall bits prefix u rest h d entry,
    SourcePair input pins d h -> U (regs d R14) <= 4611686018427366514 ->
    drive numericExecute prefix y bits = Some (u,rest) ->
    SecondExit b G h d entry u -> PairSuccess b G input pins h d entry u ->
    ListTrace b G input pins y bits prefix u rest h d.

Theorem after_second b G input pins y :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable ->
  LayoutApart (checkerImage b) G -> 0 <= b -> 2633170 + b < wordModulus ->
  InitialSource input pins -> ContinueList b G input pins y.
Proof.
  intros Layout Size Table Apart Low High Source bits prefix u rest h d entry
    Pair Bound Prior [Image _ _ _]
    [PC [Post [Space [Base [Fuel [t [es [Mem [Walk History]]]]]]]]].
  destruct (returned_tail _ _ _ _ _ _ Source Pair Walk) as [Room [Call Checked]].
  destruct (ls_transfer b G t u Layout Size Apart Low High PC Mem Image Space Base rest)
    as [ticks [s [last [Trace Branch]]]].
  pose proof (drive_more numericExecute prefix ticks y bits u rest s last Prior Trace) as Whole.
  exists t,ticks,s,last. split; [exact Walk|]. split; [exact Room|].
  split; [exact Call|]. split; [exact Checked|].
  split; [exact Trace|]. split; [exact Whole|].
  destruct Branch as [Zero|[Ticks Entry]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Entry|].
    assert (Fits : U (regs (machine u) R14) <= 4611686018427366514) by lia.
    destruct (run_ls b G t (machine u) s Low High Layout Table Apart Fits Entry) as [limit Run].
    destruct (Run last) as [steps [final [remaining [Short [Drive Exit]]]]].
    exists limit,steps,final,remaining. split; [exact Run|]. split; [exact Short|].
    split; [exact Drive|]. split.
    + exact (drive_more numericExecute ticks steps u rest s last final remaining Trace Drive).
    + split.
      * exact (drive_more numericExecute (prefix + ticks)%nat steps y bits s last
          final remaining Whole Drive).
      * split; [exact Exit|]. split; [exact (ls_cases _ _ _ _ _ Exit)|].
        exact (ls_restored b G t (machine u) s (machine final) Layout Size Entry).
Qed.

(** Specialize the continuation using the same execution witness of
    Paired. The fuel bound is the one in Success of the first traversal. *)
Theorem extend_paired b G input pins y bits prefix u rest :
  ContinueList b G input pins y ->
  U (regs (machine u) R14) <= 4611686018427366514 ->
  Paired b G input pins y bits prefix u rest ->
  exists h ticks s last,
    SourcePair input pins (machine u) h /\
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix + ticks) y bits = Some (s,last) /\
    ((ticks = 6%nat /\ X64RomPairCall.SecondZero b G h (machine u) s) \/
     (ticks = 7%nat /\ SecondEntry b G h (machine u) s /\
       exists steps final remaining,
         SecondRun b G input pins h (machine u) s steps last final remaining /\
         drive numericExecute (prefix + ticks + steps) y bits = Some (final,remaining) /\
         (ListTrace b G input pins y bits (prefix + ticks + steps)%nat
            final remaining h (machine u) \/
          PairStopped b G input pins h (machine u) s final))).
Proof.
  intros Continue Fuel [h [ticks [s [last [Pair [Trace [Whole Cases]]]]]]].
  exists h,ticks,s,last. split; [exact Pair|]. split; [exact Trace|]. split; [exact Whole|].
  destruct Cases as [Stop|[Ticks [Entry [limit [steps [final [remaining
    [All [Short [Run [LocalRun Total]]]]]]]]]]].
  - left. exact Stop.
  - right. split; [exact Ticks|]. split; [exact Entry|].
    exists steps,final,remaining. split; [exact Run|]. split; [exact Total|].
    destruct Run as [_ [Exit [Success|Stopped]]].
    + left. exact (Continue bits (prefix+ticks+steps)%nat final remaining h (machine u)
        s Pair Fuel Total Exit Success).
    + right. exact Stopped.
Qed.

Theorem mapped_list b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  ThroughMiss b d G base size sp input pins (fun y =>
    PairedTrace b G input pins y /\ ContinueList b G input pins y).
Proof.
  intros Inputs Low High Bytes Separate G.
  destruct (mapped_reader b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as [Source Before].
  split; [exact Source|].
  pose proof (reader_context Inputs) as Ctx.
  pose proof (reader_image_apart b d target base size ip pp sp input pins extra
    Inputs (text_apart _ _ _ _ _ _ _ _ _ Separate)) as Safe.
  eapply (map_miss b d G base size sp input pins); [|exact Before].
  intros w r t x y _ _ _ _ _ Previous. split; [exact Previous|].
  exact (after_second b G input pins y (ctx_layout _ _ _ _ _ _ _ _ _ Ctx)
    (abi_stack_size checkerTable base ip (List.length input) pp (List.length pins))
    (ctx_table _ _ _ _ _ _ _ _ _ Ctx) Safe Low High Source).
Qed.
End X64DriverRomLs.
