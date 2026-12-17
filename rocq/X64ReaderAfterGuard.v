(** Expose the actual remaining continuation, including all source
    equations and code-frame obligations in ThroughMiss. The equality
    below is by conversion. No continuation is postulated at the cut. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64DeclineBytes X64SetupGuardBytes X64SetupTailBytes
  X64EnterPrologueBytes X64CheckerCallBytes X64CheckModeBytes X64CheckModeFrame
  X64CheckACapBytes X64CapBodyBytes X64CheckAPinBytes X64PinLoopRun X64PinObservation
  X64PresizeBodyBytes X64PresizeRun X64DriverPresize X64InternCallBytes
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesDispatch
  X64DriverNanonFind X64NanonFindBytes X64DriverNanonMiss X64ExecutionBound
  X64GuardNumericABI AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaLCheckLoadedNames AguaLCheckLoadedReader AguaL AguaLCheckLoadedCapacity.
Import X64Words X64 X64DeclineBytes X64SetupGuardBytes X64SetupTailBytes
  X64EnterPrologueBytes X64CheckerCallBytes X64CheckModeBytes X64CheckModeFrame
  X64CheckACapBytes X64CapBodyBytes X64CheckAPinBytes X64PinLoopRun X64PinObservation
  X64PresizeBodyBytes X64PresizeRun X64DriverPresize X64InternCallBytes
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesDispatch
  X64DriverNanonFind X64NanonFindBytes X64DriverNanonMiss X64ExecutionBound
  X64GuardNumericABI AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaLCheckLoadedNames AguaLCheckLoadedReader.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReaderAfterGuard.
Local Opaque guardRun guardExecute tailRun prologueRun callRun checkModeRun capRun
  bodyRun pinRun loopSteps presizeSteps totalRun internRun internEntryRun romNamesRun
  nanonFindRun.

Definition at_presize b d G base size sp input pins (Q:state -> Prop) initial s :=
    (forall k, checkResult input pins k =
      if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k))
      then walkContinuation input pins initial k else AguaL.Error AguaL.OutOfFuel) /\
    (forall k, firstTraversal input pins (Datatypes.S (Datatypes.S (Datatypes.S k))) =
      match firstReaderResult input pins k with
      | AguaL.Error e => AguaL.Error e
      | AguaL.Ok (values,m') =>
          if AguaL.bound (W 1) (AguaL.words m' (AguaL.tier0 128)) then
            singleton (walkNames (Datatypes.S (Datatypes.S k))
              (nameCursor values) (W 50) (W 2) (vectorStore m' (W 1) values))
          else AguaL.Error AguaL.OutOfBounds
      end) /\
    totalRun b (presizeSteps input pins)
      (fun t => PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) (machine s) t /\
        internRun b 4 (fun u => AtIntern b G (presized input pins) (machine t) u /\
          (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) /\
          internEntryRun b 13 (fun v => AtRomNames b G (presized input pins) v /\
            CallerKept (dmem (machine u)) v /\
            (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) /\
            romNamesRun b 14 (fun w =>
              AtRomName b G (presized input pins)
                (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine v) w /\
              ToFirstFind b G (presized input pins) (fun x =>
                nanonFindRun b 42 (fun y => FirstMiss b G (presized input pins) x y /\
                  (forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q) /\ Q y) x) w) v) u) t) s.

Definition FromStores b d G base size sp input pins Q :=
  let K := at_presize b d G base size sp input pins Q in
  tailRun b (10901 + 3)%nat
    (prologueRun 12 (callRun b 3 (checkModeRun b 14
      (fun initial => capRun b 9 (bodyRun b 968
        (pinRun b 7 (pinRun b loopSteps (K initial)))) initial)))).

Lemma through_guard b d G base size sp input pins Q :
  ThroughMiss b d G base size sp input pins Q =
    guardRun b 24 (FromStores b d G base size sp input pins Q) (State d (imagePC b 0)).
Proof. reflexivity. Qed.

Theorem after_guard b d G base size sp input pins Q bits t rest :
  ThroughMiss b d G base size sp input pins Q ->
  drive (guardExecute b) 24 (State d (imagePC b 0)) bits = Some (t,rest) ->
  FromStores b d G base size sp input pins Q t.
Proof.
  rewrite through_guard. intros Run Trace.
  exact (guard_post_drive b 24 (FromStores b d G base size sp input pins Q)
    (State d (imagePC b 0)) Run bits t rest Trace).
Qed.
End X64ReaderAfterGuard.
