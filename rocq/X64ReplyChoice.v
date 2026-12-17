(** From the linked first return to an external answer or phase B.
    The source interpreter at the larger reader depth can outrun the
    driver's shorter one. Keep the exceptional fuel case explicit. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64CallHoare X64DeclineBytes
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64AbiOverlay X64InternalImage
  X64ReservedRows X64FrontRejectSource X64CheckAFuel X64ReplyRows X64ReplyResult
  X64ReplyFinish X64ReplyRoute X64ReplyDone
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMemoryFrame
  AguaLCompilerOutcome AguaLTrampolineExit AguaLAbiLayout AguaLDriverSavedWords
  AguaLDriverBranches AguaLDriverBranchFrame AguaLDriverNextState
  AguaLDriverSource AguaLDriverSuccess AguaLDriverObservation
  AguaL AguaCheckerTable AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64Memory X64Frames X64CallHoare X64DeclineBytes
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64AbiOverlay X64InternalImage
  X64ReservedRows X64FrontRejectSource X64CheckAFuel X64ReplyRows X64ReplyResult
  X64ReplyFinish X64ReplyRoute X64ReplyDone
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMemoryFrame
  AguaLCompilerOutcome AguaLTrampolineExit AguaLAbiLayout AguaLDriverSavedWords
  AguaLDriverBranches AguaLDriverBranchFrame AguaLDriverNextState
  AguaLDriverSource AguaLDriverSuccess AguaLDriverObservation.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyChoice.
Local Opaque driverStatusState checkerTable checkerImage checkOriginal
  checkerDriverFirst checkerDriverSecond drive numericExecute.

Definition FirstValue input pins :=
  DriverResult (checkOriginal input pins) checkerDriverSecond.
Definition AtShorterDepth input pins :=
  checkerDriverFirst input pins = AguaL.Error AguaL.OutOfFuel \/
  (checkerDriverFirst input pins <> AguaL.Error AguaL.OutOfFuel /\
   checkerDriverFirst input pins = checkOriginal input pins /\
   checkerDriverResult input pins = FirstValue input pins).

Lemma exact_depth input pins : AtShorterDepth input pins.
Proof.
  destruct (source_cases input pins) as [Fuel|[NotFuel Same]]; [left; exact Fuel|].
  right. split; [exact NotFuel|]. split; [exact Same|].
  unfold checkerDriverResult. rewrite Same. reflexivity.
Qed.

Lemma short_reply input pins d :
  SourceReply (FirstValue input pins) d ->
  checkerDriverFirst input pins = AguaL.Error AguaL.OutOfFuel \/
  SourceReply (checkerDriverResult input pins) d.
Proof.
  intro R. destruct (exact_depth input pins) as [Fuel|[_ [_ Equal]]].
  - left. exact Fuel.
  - right. rewrite Equal. exact R.
Qed.

Lemma direct_reply input pins d :
  SourceReply (checkOriginal input pins) d ->
  (regs d RDX <> W 0 \/ U (regs d RAX) < halfModulus) ->
  SourceReply (FirstValue input pins) d.
Proof.
  intros [Resource|[[Zero [vs [m [Run Value]]]]|[Fault [e [Error Other]]]]] Last.
  - left. exact Resource.
  - destruct Last as [Nonzero|Small]; [contradiction|].
    right. left. split; [exact Zero|]. exists vs,m. split; [|exact Value].
    unfold FirstValue,DriverResult. rewrite Run. cbn beta iota zeta. rewrite <- Value, (proj2 (Z.ltb_lt _ _) Small).
    reflexivity.
  - right. right. split; [exact Fault|]. exists e. split; [|exact Other].
    unfold FirstValue,DriverResult. rewrite Error. reflexivity.
Qed.

Record FirstFrame b base sp original target d : Prop := {
  ff_stack : regs d RSP = address (sp+8);
  ff_base : regs d R15 = address base;
  ff_bx : regs d RBX = regs original RBX;
  ff_12 : regs d R12 = regs original R12;
  ff_13 : regs d R13 = regs original R13;
  ff_14 : regs d R14 = regs original R14;
  ff_bp : regs d RBP = regs original RBP;
  ff_back : load 8 (dmem d) (callSP d) = Some (U (imagePC b 55));
  ff_words : DriverWords checkerTable base (regs original R15) target (dmem d);
  ff_image : LoadedImage (checkerImage b) (dmem d)
}.

Definition FirstBranch b G base sp input pins original target d :=
  let start := State d (offset (routeStart b) 0) in
  (exists n final,
     (n = 10%nat \/ n = 13%nat) /\
     Direct n start (State final target) /\
     Returned G sp original (checkOriginal input pins) final /\
     LoadedImage (checkerImage b) (dmem final) /\
     regs final RAX = regs d RAX /\ regs final RDX = regs d RDX /\
     (regs d RDX <> W 0 \/ U (regs d RAX) < halfModulus) /\
     SourceReply (FirstValue input pins) final /\
     (checkerDriverFirst input pins = AguaL.Error AguaL.OutOfFuel \/
       SourceReply (checkerDriverResult input pins) final)) \/
  (let next := second b d in
   Direct 10 start (State next (seqPC b)) /\
   LoadedImage (checkerImage b) (dmem next) /\
   regs d RDX = W 0 /\ halfModulus <= U (regs d RAX) /\
   regs next RSP = address sp /\ regs next R8 = address base /\
   regs next RSI = W 0 /\ regs next RDX = sub (regs d RAX) (W halfModulus) /\
   load 8 (dmem next) (address sp) = Some (U (donePC b)) /\
   dmem next = store 8 (dmem d) (address sp) (U (donePC b)) /\
   exists vs m, checkOriginal input pins = AguaL.Ok (vs,m) /\
     regs d RAX = hd (W 0) vs /\ MemRel G m (dmem d) /\
     FirstValue input pins = checkerDriverSecond (regs next RDX) m /\
     (checkerDriverFirst input pins = AguaL.Error AguaL.OutOfFuel \/
        checkerDriverResult input pins = checkerDriverSecond (regs next RDX) m)).

Lemma first_branch b G base size ip ni pp np sp input pins original target d :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable ->
  AbiImageApart (checkerImage b) base size ip ni pp np sp ->
  HeapDisjointAddresses G (region (address sp) 8) ->
  FirstFrame b base sp original target d ->
  ProgramOutcome G (checkOriginal input pins) d ->
  FirstBranch b G base sp input pins original target d.
Proof.
  intros Low High Layout Table Apart Safe Frame Outcome.
  destruct Frame as [SP Base BX V12 V13 V14 BP Back Words Image].
  assert (Count : (0 < nres (layoutTable G))%nat).
  { rewrite Table, (proj1 checker_return_info). lia. }
  assert (Early : forall n t,
    (n = 2%nat \/ n = 5%nat) ->
    Direct n (State d (offset (routeStart b) 0)) (State t (donePC b)) ->
    dmem t = dmem d ->
    (forall r, r <> RCX -> regs t r = regs d r) ->
    ProgramOutcome G (checkOriginal input pins) t ->
    (regs d RDX <> W 0 \/ U (regs d RAX) < halfModulus) ->
    FirstBranch b G base sp input pins original target d).
  { intros n t Length Trace Memory Registers Reply Decision.
    assert (Slot : callSP t = callSP d).
    { unfold callSP. rewrite Registers by discriminate. reflexivity. }
    assert (Code : LoadedImage (checkerImage b) (dmem t)) by (rewrite Memory; exact Image).
    assert (Own : load 8 (dmem t) (callSP t) = Some (U (imagePC b 55)))
      by (rewrite Slot,Memory; exact Back).
    assert (Stored : DriverWords checkerTable base (regs original R15) target (dmem t))
      by (rewrite Memory; exact Words).
    pose proof (actual_done b G base size ip ni pp np sp t original target (U (imagePC b 55))
      (checkOriginal input pins) Low High Layout Apart Safe Code Own Stored
      (eq_trans (Registers RSP ltac:(discriminate)) SP)
      (eq_trans (Registers R15 ltac:(discriminate)) Base)
      (eq_trans (Registers RBX ltac:(discriminate)) BX)
      (eq_trans (Registers R12 ltac:(discriminate)) V12)
      (eq_trans (Registers R13 ltac:(discriminate)) V13)
      (eq_trans (Registers R14 ltac:(discriminate)) V14)
      (eq_trans (Registers RBP ltac:(discriminate)) BP) Reply) as Done.
    set (f := returnedDriver t target (regs original R15)) in *.
    destruct Done as [Steps [Return [Loaded [AX DX]]]].
    rewrite Registers in AX,DX by discriminate.
    assert (FinalReply : SourceReply (FirstValue input pins) f).
    { apply direct_reply.
      - exact (source_reply G _ _ Count (returned_outcome Return)).
      - rewrite AX, DX. exact Decision. }
    left. exists (n+8)%nat,f. split; [lia|].
    split; [exact (direct_more n 8 _ _ _ Trace Steps)|].
    exact (conj Return (conj Loaded (conj AX (conj DX (conj Decision
      (conj FinalReply (short_reply input pins f FinalReply))))))). }
  destruct (choose_route b d _ (route_slice b _ Low High Image) Back)
    as [[Status Run]|[[Zero [Small Run]]|[Zero [Large Run]]]].
  - refine (Early 2%nat (driverStatusState d) (or_introl eq_refl) Run
      (driver_status_memory d) _ (driver_status_outcome _ _ _ Outcome) (or_introl Status)).
    intros r _. exact (driver_status_register d r).
  - refine (Early 5%nat (tested d) (or_intror eq_refl) Run _
      _ (driver_marker_outcome _ _ _ (driver_status_outcome _ _ _ Outcome)) (or_intror Small)).
    + unfold tested. rewrite driver_marker_memory,driver_status_memory. reflexivity.
    + intros r Other. unfold tested. rewrite driver_marker_register by exact Other.
      exact (driver_status_register d r).
  - right. split; [exact Run|].
    assert (Stack : regs (tested d) RSP = address (sp+8)).
    { unfold tested. rewrite driver_marker_register by discriminate.
      rewrite driver_status_register. exact SP. }
    assert (Next : dmem (second b d) = store 8 (dmem d) (address sp) (U (donePC b))).
    { unfold second. rewrite (driver_second_memory _ _ _ Stack).
      unfold tested. rewrite driver_marker_memory, driver_status_memory. reflexivity. }
    destruct (second_values b d) as [Range [SI [V8 _]]]. rewrite Base in V8.
    split.
    + rewrite Next. exact (stack_word_image b (dmem d) sp base size ip ni pp np _ Apart Image).
    + split; [exact Zero|]. split; [exact Large|].
      split; [exact (driver_second_stack (tested d) sp (donePC b) Stack)|].
      split; [exact V8|]. split; [exact SI|]. split; [exact Range|].
      split; [exact (driver_second_return (tested d) sp (donePC b) Stack)|].
      split; [exact Next|].
      destruct (driver_successful_word G _ d Count Outcome Zero) as (vs & m & OK & Value & Heap).
      exists vs,m. split; [exact OK|]. split; [exact Value|]. split; [exact Heap|].
      assert (Second : FirstValue input pins = checkerDriverSecond (regs (second b d) RDX) m).
      { unfold FirstValue,DriverResult.
        rewrite OK. cbn beta iota zeta. rewrite <- Value, (proj2 (Z.ltb_ge _ _) Large), Range. reflexivity. }
      split; [exact Second|].
      destruct (exact_depth input pins) as [Fuel|[_ [_ Same]]].
      * left. exact Fuel.
      * right. exact (eq_trans Same Second).
Qed.
End X64ReplyChoice.
