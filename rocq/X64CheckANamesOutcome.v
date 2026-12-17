(** Relate either traversal's failure to the original reserved call,
    including the first traversal's recursive depth. No successful
    name, source heap, or upper bound on a returned handle is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckerCallBytes X64DriverRomBlock X64NstrPush X64RomVectorMemory
  X64RomNamesRemaining X64RomPairCall X64RomPairRun X64DriverRomLs
  X64ReservedTrace X64CheckAPair X64DriverCheckASlots X64DriverCheckAReturn
  X64DriverCheckAComplete X64CheckAReservedStops X64CheckAReservedOutcome
  AguaL AguaLAbiLayout AguaLCheckLoadedNames AguaLRomPairSource
  AguaLInitialReaderAbi AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckerCallBytes X64DriverRomBlock X64NstrPush X64RomVectorMemory
  X64RomNamesRemaining X64RomPairCall X64RomPairRun X64DriverRomLs
  X64ReservedTrace X64CheckAPair X64DriverCheckASlots X64DriverCheckAReturn
  X64DriverCheckAComplete X64CheckAReservedStops X64CheckAReservedOutcome
  AguaLAbiLayout AguaLCheckLoadedNames AguaLRomPairSource AguaLInitialReaderAbi.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckANamesOutcome.
Local Opaque drive numericExecute checkerTable AguaCheckerInlinedData0001
  abiFuelM nstrPushed vectorHeap walkNames AguaL.run.

Lemma full_reserved input pins :
  InitialSource input pins -> fullCall input pins = afterReturned input pins abiFuelM.
Proof. exact (is_full_call input pins). Qed.

Local Opaque fullCall.
Lemma first_error input pins e :
  InitialSource input pins ->
  walkRest (nstrPushed input pins) = AguaL.Error e ->
  fullCall input pins = AguaL.Error e.
Proof.
  intros Source Error. rewrite (full_reserved input pins Source).
  change (walkNames abiFuelM (W 12) (W 50) (W 2) (vectorHeap (nstrPushed input pins))
    = AguaL.Error e) in Error.
  pose proof (pair_resume input pins abiFuelM) as Pair.
  cbn zeta in Pair. rewrite Error in Pair. exact Pair.
Qed.

Lemma first_stop b G input pins extra z final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra -> InitialSource input pins ->
  X64RomNamesRemaining.Stopped b G (nstrPushed input pins) z final ->
  X64DriverCheckAReturn.Stopped b input pins final.
Proof.
  intros Fit Prefix Source [_ [[PC [e [Err [_ Plain]]]]|[[PC [SourceAbort _]]|Fuel]]].
  - exact (plain_stop b input pins extra final e Fit Prefix PC Plain
      (first_error input pins e Source Err)).
  - exact (abort_stop b input pins extra final Fit Prefix PC
      (first_error input pins _ Source SourceAbort)).
  - left. exact Fuel.
Qed.

Lemma second_stop b G input pins extra h d s final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra -> InitialSource input pins ->
  PairStopped b G input pins h d s final -> X64DriverCheckAReturn.Stopped b input pins final.
Proof.
  intros Fit Prefix Source [_ [[PC [e [_ [_ [Err Plain]]]]]|[[PC [_ [_ SourceAbort]]]|Fuel]]].
  - exact (plain_stop b input pins extra final e Fit Prefix PC Plain
      (eq_trans (full_reserved input pins Source) Err)).
  - exact (abort_stop b input pins extra final Fit Prefix PC
      (eq_trans (full_reserved input pins Source) SourceAbort)).
  - left. exact Fuel.
Qed.

Lemma pair_outcome b d target base size ip pp sp input pins extra y bits prefix u rest :
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReaderInputs b d target base size ip pp sp input pins extra -> Setup b G ->
  InitialSource input pins -> PairContinued b G input pins y bits prefix u rest ->
  Outcome b G input pins y bits.
Proof.
  intros G Inputs SetupOk Source (h & ticks & s & last & _ & _ & Whole & Cases).
  destruct Cases as [[_ [_ [_ [Fuel _]]]]|[_ [_ More]]].
  - exact (stopped_run b G input pins y bits (prefix+ticks)%nat s last Whole (or_introl Fuel)).
  - destruct More as (limit & steps & final & remaining & _ & _ & _ & _ & Total & Branch).
    destruct Branch as [[_ [_ Next]]|Stop].
    + exact (list_outcome b d target base size ip pp sp input pins extra y bits
        (prefix+ticks+steps)%nat final remaining h (machine u) Inputs SetupOk Next).
    + destruct (reader_bounds b d target base size ip pp sp input pins extra Inputs) as [Fit Prefix].
      exact (stopped_run b G input pins y bits (prefix+ticks+steps)%nat final remaining Total
        (second_stop b G input pins extra h (machine u) s final Fit Prefix Source Stop)).
Qed.

Theorem names_outcome b d target base size ip pp sp input pins extra y bits
    before ticks z last prefix :
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReaderInputs b d target base size ip pp sp input pins extra -> Setup b G ->
  InitialSource input pins -> drive numericExecute prefix y bits = Some (z,last) ->
  NamesContinued b G input pins before ticks z last prefix y bits ->
  Outcome b G input pins y bits.
Proof.
  intros G Inputs SetupOk Source Prior [_ Cases].
  destruct Cases as [[_ [_ Fuel]]|[_ [_ [_ More]]]].
  - exact (stopped_run b G input pins y bits prefix z last Prior (or_introl Fuel)).
  - destruct More as (steps & u & rest & _ & Whole & _ & Branch).
    destruct Branch as [[_ [_ Next]]|Stop].
    + exact (pair_outcome b d target base size ip pp sp input pins extra y bits
        (prefix+steps)%nat u rest Inputs SetupOk Source Next).
    + destruct (reader_bounds b d target base size ip pp sp input pins extra Inputs) as [Fit Prefix].
      exact (stopped_run b G input pins y bits (prefix+steps)%nat u rest Whole
        (first_stop b G input pins extra z u Fit Prefix Source Stop)).
Qed.
End X64CheckANamesOutcome.
