(** On a nonzero status or an unmarked value the new numeric exit
    itself meets CheckerReturn and DriverOutcome. On a marked value
    the actual phase-B state is exposed, with SeqCall, the original
    heap and the exact shorter-depth source equation. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Ownership X64CodeOverlay X64InternalImage
  X64ExecutionBound X64NumericExecution X64MainMoves X64TextImage
  X64FrontRejectSource X64ReplyRows X64ReplyResult X64ReplyRoute X64ReplyChoice
  X64ActualOwnership X64ActualStatus
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout
  AguaLAbiCall AguaLAbiSequential AguaLAbiSequentialCall AguaLCompilerOutcome
  AguaLTrampolineExit AguaLDriverFirstReturned AguaLDriverSavedWords
  AguaLDriverSource AguaLDriverSuccess AguaLDriverObservation
  AguaLCheckerGuarded AguaLLoadedDriver AguaLCheckerImage AguaLNumericChecker
  AguaLCheckerABIResult
  AguaL AguaCheckerTable AguaCheckerCompleteDriverExecution
  AguaCheckerDriverAcceptance.
Import ListNotations X64Words X64 X64Memory X64Ownership X64CodeOverlay X64InternalImage
  X64ExecutionBound X64NumericExecution X64MainMoves X64TextImage
  X64FrontRejectSource X64ReplyRows X64ReplyResult X64ReplyRoute X64ReplyChoice
  X64ActualOwnership X64ActualStatus
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout
  AguaLAbiCall AguaLAbiSequential AguaLAbiSequentialCall AguaLCompilerOutcome
  AguaLTrampolineExit AguaLDriverFirstReturned AguaLDriverSavedWords
  AguaLDriverSource AguaLDriverSuccess AguaLDriverObservation
  AguaLCheckerGuarded AguaLLoadedDriver AguaLCheckerImage AguaLNumericChecker
  AguaLCheckerABIResult.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ActualReply.
Local Opaque Nat.pow checkerTable checkerText checkOriginal
  checkerDriverFirst checkerDriverSecond drive numericExecute.

Lemma phase_result G H first second d :
  (0 < nres (layoutTable G))%nat -> ProgramOutcome G first d ->
  (regs d RDX <> W 0 \/ U (regs d RAX) < halfModulus) ->
  ProgramOutcome (DriverLayout G H first) (DriverResult first second) d.
Proof.
  intros Count Outcome Early.
  destruct (X64Words.eqb (regs d RDX) (W 0)) eqn:Test.
  - pose proof (proj1 (eqb_spec _ _) Test) as Zero.
    destruct Early as [Bad|Low]; [contradiction|].
    destruct (driver_unmarked_source G H first second d Count Outcome Zero Low) as [Layout Result].
    rewrite Layout,Result. exact Outcome.
  - exact (driver_failure_outcome G H first second d Outcome (proj1 (eqb_false _ _) Test)).
Qed.

Lemma actual_program G H input pins f :
  layoutTable G = checkerTable -> ProgramOutcome G (checkOriginal input pins) f ->
  (regs f RDX = W 1 \/ checkerDriverFirst input pins = checkOriginal input pins) ->
  (regs f RDX <> W 0 \/ U (regs f RAX) < halfModulus) ->
  ProgramOutcome (DriverLayout G H (checkerDriverFirst input pins))
    (checkerDriverResult input pins) f.
Proof.
  intros Table Outcome [Resource|Same] Early; [left; exact Resource|].
  assert (Count : (0 < nres (layoutTable G))%nat).
  { rewrite Table, (proj1 checker_return_info). lia. }
  unfold checkerDriverResult. rewrite Same.
  exact (phase_result G H _ checkerDriverSecond f Count Outcome Early).
Qed.

Theorem direct_abi b base size ip pp sp input pins d target f :
  0 <= b -> 2633170+b < wordModulus ->
  AbiCall base size ip pp sp input pins target d -> CheckerFits size input pins ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  Returned G sp d (checkOriginal input pins) f -> LoadedImage (checkerImage b) (dmem f) ->
  (regs f RDX = W 1 \/ checkerDriverFirst input pins = checkOriginal input pins) ->
  (regs f RDX <> W 0 \/ U (regs f RAX) < halfModulus) ->
  CheckerReturn b base size ip pp sp input pins d target (State f target) /\
    DriverOutcome d target input pins (State f target).
Proof.
  intros Low High Call Fits G [SP V15 BX V12 V13 V14 BP Outcome] Image Valid Early.
  assert (Return : ReturnedAt (DriverLayout G (seqLayout checkerTable base 240 241 242 132)
    (checkerDriverFirst input pins)) sp d target (checkerDriverResult input pins) (State f target)).
  { split; [reflexivity|]. constructor.
    - exact SP.
    - exact V15.
    - exact BX.
    - exact V12.
    - exact V13.
    - exact V14.
    - exact BP.
    - exact (actual_program G _ input pins f eq_refl Outcome Valid Early). }
  pose proof (driver_verdict base ip pp sp input pins d target _ Return) as Verdict.
  assert (Post : CheckerReturn b base size ip pp sp input pins d target (State f target)).
  { split.
    - split; [exact Image|]. split; [exact Return|].
      split; [|intros _; exact Fits]. intros Status Word.
      exact (proj2 (proj1 (proj2 Verdict) (conj Status Word))).
    - split; [|exact Verdict].
      exact (text_retained (1500476+b) checkerText (dmem f)
        ltac:(lia) ltac:(rewrite checker_extent; lia) Image). }
  exact (conj Post (driver_outcome b base size ip pp sp input pins d target _ Call Post)).
Qed.

Definition EnteredSecond b base size ip pp sp input pins d target f :=
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  pc f = seqPC b /\ LoadedImage (checkerImage b) (dmem (machine f)) /\
  SeqCall checkerTable base size sp (donePC b) (machine f) /\
  DriverWords checkerTable base (regs d R15) target (dmem (machine f)) /\
  regs (machine f) RSI = W 0 /\
  exists u vs m, f = State (second b u) (seqPC b) /\
    FirstFrame b base sp d target u /\
    DriverPreserved checkerTable base sp d target (tested u) /\
    checkerDriverFirst input pins = AguaL.Ok (vs,m) /\
    checkOriginal input pins = AguaL.Ok (vs,m) /\
    regs u RDX = W 0 /\ regs u RAX = hd (W 0) vs /\
    halfModulus <= U (regs u RAX) /\
    regs (machine f) RDX = sub (regs u RAX) (W halfModulus) /\
    MemRel G m (dmem u) /\ MemRel G m (dmem (machine f)) /\
    checkerDriverResult input pins = checkerDriverSecond (regs (machine f) RDX) m.

Definition Routed b base size ip pp sp input pins d target f :=
  (CheckerReturn b base size ip pp sp input pins d target f /\ DriverOutcome d target input pins f) \/
  EnteredSecond b base size ip pp sp input pins d target f.

Theorem route_reply b base size ip pp sp input pins d target s start k bits tail :
  0 <= b -> 2633170+b < wordModulus ->
  AbiCall base size ip pp sp input pins target d -> CheckerFits size input pins ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  LayoutOk G -> Precise b G base sp input pins d target s ->
  drive numericExecute k (State d start) bits = Some (s,tail) ->
  exists n f, (21 <= n <= 33)%nat /\ Direct n s f /\
    drive numericExecute (k+n) (State d start) bits = Some (f,tail) /\
    Routed b base size ip pp sp input pins d target f.
Proof.
  intros Low High Call Fits G Layout (ticks & u & Count & Reach & Frame & Valid & Choice) Prefix.
  pose proof (drive_more _ k ticks _ _ _ _ _ _ Prefix (Reach tail)) as ToRoute.
  destruct Choice as [(n & f & Len & Run & Return & Image & AX & DX & Early & _)
    |[Run [Image [Zero [Large [_ [_ [SI [Range [_ [_ Source]]]]]]]]]]].
  - pose proof (direct_more ticks n _ _ _ Reach Run) as Move.
    exists (ticks+n)%nat,(State f target). split; [lia|].
    split; [exact Move|]. split; [exact (drive_more _ _ _ _ _ _ _ _ _ Prefix (Move tail))|].
    left. apply (direct_abi b base size ip pp sp input pins d target f Low High Call Fits Return Image).
    + rewrite DX. exact Valid.
    + rewrite DX, AX. exact Early.
  - pose proof (direct_more ticks 10 _ _ _ Reach Run) as Move.
    exists (ticks+10)%nat,(State (second b u) (seqPC b)). split; [lia|].
    split; [exact Move|]. split; [exact (drive_more _ _ _ _ _ _ _ _ _ Prefix (Move tail))|].
    destruct Valid as [Resource|Same].
    { exfalso. exact (proj1 driver_status_distinct (eq_trans (eq_sym Zero) Resource)). }
    destruct Source as (vs & m & Original & Value & Memory & Result & _).
    assert (Own : Keeps d u).
    { exact (drive_keeps _ _ _ _ _ ToRoute). }
    destruct (phase_b_call b base size ip pp sp input pins d target u m
      Call (proj1 Fits) Layout Frame Own Memory) as [Preserved [Seq [New Saved]]].
    right. split; [reflexivity|]. split; [exact Image|]. split; [exact Seq|].
    split; [exact Saved|]. split; [exact SI|]. exists u,vs,m.
    split; [reflexivity|]. split; [exact Frame|]. split; [exact Preserved|].
    split; [exact (eq_trans Same Original)|]. split; [exact Original|].
    split; [exact Zero|]. split; [exact Value|]. split; [exact Large|]. split; [exact Range|].
    split; [exact Memory|]. split; [exact New|].
    unfold checkerDriverResult. rewrite Same. exact Result.
Qed.
End X64ActualReply.
