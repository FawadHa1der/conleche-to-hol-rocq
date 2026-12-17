(** A common trace for the three guarded calls in intern_reserved_pins.
    The handle being checked is always the preceding return register.
    Consume only the remaining choice stream of the original execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64MainMoves X64AbiMemRelHidden X64InternalImage
  X64CheckerCallBytes X64CheckAPinBytes X64RomNamesHead X64RomPairFrame X64RomPairRun
  X64ReservedRows X64ReservedEntry X64ReservedCall X64ReservedRestore X64ReservedRun
  X64DriverRomLs AguaL AguaLCompileContext AguaLFunctionAllocation AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract AguaLReservedTail
  AguaCheckerTable AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64MainMoves X64AbiMemRelHidden X64InternalImage
  X64CheckerCallBytes X64CheckAPinBytes X64RomNamesHead X64RomPairFrame X64RomPairRun
  X64ReservedRows X64ReservedEntry X64ReservedCall X64ReservedRestore X64ReservedRun
  X64DriverRomLs AguaLCompileContext AguaLFunctionAllocation AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract AguaLReservedTail.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReservedTrace.
Local Opaque drive numericExecute checkerTable AguaCheckerInlinedProgram AguaL.run secondDepth.

Definition Reply := AguaL.result (list word * AguaL.mem).
Definition Branch := word -> AguaL.mem -> Reply.
Definition guardValue (v : word) (next : Reply) :=
  if tooLarge v then AguaL.Error (AguaL.Aborted (W 0)) else next.

Lemma wide v : 4294967296 <= U v -> tooLarge v = true.
Proof. intro H. apply Z.leb_le. exact H. Qed.
Lemma narrow v : U v < 4294967296 -> tooLarge v = false.
Proof. intro H. apply Z.leb_gt. exact H. Qed.

Record Setup b G : Prop := {
  su_layout : LayoutOk G;
  su_size : StackSize G;
  su_table : layoutTable G = checkerTable;
  su_apart : LayoutApart (checkerImage b) G;
  su_low : 0 <= b;
  su_high : 2633170 + b < wordModulus
}.

Record Ready b G input pins p u m (next : Branch) : Prop := {
  rd_pc : pc u = p;
  rd_memory : MemRel G m (dmem (machine u));
  rd_image : LoadedImage (checkerImage b) (dmem (machine u));
  rd_space : Distance G (machine u) = 1073741712;
  rd_table : U (regs (machine u) R15) = Z.of_nat (tableAddress G);
  rd_fuel : U (regs (machine u) R14) <= 4611686018427366514;
  rd_room : room m;
  rd_call : fullCall input pins =
    guardValue (regs (machine u) RAX) (next (regs (machine u) RAX) m)
}.

Definition dispatch f (reload : bool) (k : word -> Branch) : Branch :=
  fun v m => accept (reservedInline f (if reload then [v] else []) m) (k v).

Definition ResumeAt := nat -> state -> Bits -> AguaL.mem -> Prop.

Section Trace.
Variables b : Z.
Variable G : physicalLayout.
Variables input pins : list byte.
Variable y : state.
Variable bits : Bits.

Definition Finished s final :=
  GPost G (frameTop (machine s) 0) (machine s) (machine final) /\
  ((pc final = pinErrorPC b /\ exists e, fullCall input pins = AguaL.Error e /\ PlainError e) \/
   (pc final = W (b + 1763554) /\
     fullCall input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RBX))) \/
   pc final = exhaustedPC b).

Definition Back p j d s final m next :=
  Ready b G input pins p final m next /\
  TPost G 0 (machine s) (machine final) /\ ReservedRestored G j d (machine final).

Definition Leg j reload dest ret f fd (k : word -> Branch) (continue : ResumeAt)
    prefix u rest h :=
  let d := machine u in let args := reservedArgs reload d in
  exists ticks s last,
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix + ticks) y bits = Some (s,last) /\
    ((ticks = 4%nat /\ GuardRejected b G h j d s /\
        fullCall input pins = AguaL.Error (AguaL.Aborted (W 0))) \/
     (ticks = burnedSteps reload /\ GuardExhausted b G h j reload d s) \/
     (ticks = Datatypes.S (burnedSteps reload) /\
       ReservedEntry b G h j reload dest ret d s /\
       exists limit steps final remaining,
         (forall choices, exists n finish tail, (n <= limit)%nat /\
           drive numericExecute n s choices = Some (finish,tail) /\
           ReservedExit b G f fd args h s ret finish) /\
         (steps <= limit)%nat /\
         drive numericExecute steps s last = Some (final,remaining) /\
         drive numericExecute (prefix + ticks + steps) y bits = Some (final,remaining) /\
         ReservedExit b G f fd args h s ret final /\
         ReservedOutcome b G f args h s ret final /\
         (Finished s final \/
          exists vs m, reservedInline f args h = AguaL.Ok (vs,m) /\
            reservedOriginal f args h = AguaL.Ok (vs,m) /\
            regs (machine final) RAX = hd (W 0) vs /\
            Back ret j d s final m (k (regs d RAX)) /\
            continue (prefix+ticks+steps)%nat final remaining m))).

Lemma exit_branch f args h s ret final next :
  room h -> fullCall input pins = accept (reservedInline f args h) next ->
  ReservedOutcome b G f args h s ret final ->
  Finished s final \/
  (pc final = ret /\ TPost G 0 (machine s) (machine final) /\
    exists vs m, reservedInline f args h = AguaL.Ok (vs,m) /\
      reservedOriginal f args h = AguaL.Ok (vs,m) /\
      MemRel G m (dmem (machine final)) /\ regs (machine final) RAX = hd (W 0) vs /\
      room m /\ fullCall input pins =
        guardValue (regs (machine final) RAX) (next (regs (machine final) RAX) m)).
Proof.
  intros Room Call [[PC [Post [vs [m [Value [Original [Memory Rax]]]]]]]|[Post Stop]].
  - right. split; [exact PC|]. split; [exact Post|]. exists vs,m.
    split; [exact Value|]. split; [exact Original|]. split; [exact Memory|].
    split; [exact Rax|]. split.
    + exact (room_call secondDepth f args h vs m Value Room).
    + rewrite Rax, Call, Value. reflexivity.
  - left. split; [exact Post|].
    destruct Stop as [[PC [e [Error [Original Plain]]]]|[[PC [Error Original]]|PC]].
    + left. split; [exact PC|]. exists e. split; [rewrite Call, Error; reflexivity|exact Plain].
    + right. left. split; [exact PC|]. rewrite Call, Error. reflexivity.
    + right. right. exact PC.
Qed.

Theorem guarded_call p xs j reload dest f fd k (continue : ResumeAt) prefix u rest h :
  (j < 5)%nat -> LinkedSlice b p xs -> CallRows b p xs j reload dest ->
  AguaL.lookup AguaCheckerInlinedProgram f = Some fd ->
  checkerLabel b (functionLabel f) = dest ->
  AguaL.nparams fd = reservedArity reload -> (functionFrame fd <= 7)%nat ->
  statementResults (AguaL.body fd) = 1%nat ->
  Setup b G ->
  drive numericExecute prefix y bits = Some (u,rest) ->
  Ready b G input pins p u h (dispatch f reload k) ->
  (forall n s final remaining m,
    drive numericExecute n y bits = Some (final,remaining) ->
    Back (nextPC p reload) j (machine u) s
      final m (k (regs (machine u) RAX)) ->
    continue n final remaining m) ->
  Leg j reload dest (nextPC p reload) f fd k continue prefix u rest h.
Proof.
  intros J Linked Rows Lookup Label Arity Frame Results
    [Layout Size Table Apart Low High] Prior
    [PC Memory Loaded Space Base Fuel Room Call] Next.
  destruct (reserved_transfer b p xs j reload dest G h u J Linked Rows
    Layout Size Apart Low High PC Memory Loaded Space Base rest)
    as [ticks [s [last [Trace Cases]]]].
  pose proof (drive_more numericExecute prefix ticks y bits u rest s last Prior Trace) as Whole.
  exists ticks,s,last. split; [exact Trace|]. split; [exact Whole|].
  destruct Cases as [[Ticks Reject]|[[Ticks Stop]|[Ticks Entry]]].
  - left. split; [exact Ticks|]. split; [exact Reject|].
    rewrite Call. unfold guardValue. rewrite (wide _ (proj1 (proj2 Reject))). reflexivity.
  - right. left. exact (conj Ticks Stop).
  - right. right. split; [exact Ticks|]. split; [exact Entry|].
    destruct (run_reserved_internal b G f fd h j reload dest (nextPC p reload)
      (machine u) s Lookup Label Arity Frame Low High Layout Table Apart Fuel Entry)
      as [limit Run].
    destruct (Run last) as [steps [final [remaining [Fits [Drive Exit]]]]].
    pose proof (drive_more numericExecute (prefix+ticks)%nat steps y bits s last
      final remaining Whole Drive) as Total.
    pose proof (reserved_cases _ _ _ _ _ _ _ _ _ Results Exit) as Outcome.
    exists limit,steps,final,remaining. split; [exact Run|]. split; [exact Fits|].
    split; [exact Drive|]. split; [exact Total|]. split; [exact Exit|]. split; [exact Outcome|].
    unfold guardValue in Call.
    rewrite (narrow _ (re_fits _ _ _ _ _ _ _ _ _ Entry)) in Call.
    destruct (exit_branch f (reservedArgs reload (machine u)) h s (nextPC p reload) final
      (k (regs (machine u) RAX)) Room Call Outcome)
      as [Stop|[Ret [Post [vs [m [Value [Original [Mem [Rax [Cap Result]]]]]]]]]].
    + left. exact Stop.
    + right. exists vs,m. split; [exact Value|]. split; [exact Original|]. split; [exact Rax|].
      pose proof (reserved_restored b G h j reload dest (nextPC p reload)
        (machine u) s (machine final) J Layout Size Entry Post) as Restored.
      assert (ReadyAt : Ready b G input pins (nextPC p reload) final m (k (regs (machine u) RAX))).
      { constructor.
        - exact Ret.
        - exact Mem.
        - exact (proj1 (proj2 Exit)).
        - exact (rr_space _ _ _ _ Restored).
        - exact (rr_table _ _ _ _ Restored).
        - pose proof (rr_fuel _ _ _ _ Restored). lia.
        - exact Cap.
        - exact Result. }
      pose proof (conj ReadyAt (conj Post Restored)) as Returned.
      split; [exact Returned|]. exact (Next _ s _ _ _ Total Returned).
Qed.
End Trace.
End X64ReservedTrace.
