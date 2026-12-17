(** Complete the normal return using the same bits and the same
    post-compaction heap. For abnormal returns, separate plain errors,
    coded aborts and exhausted machine counters. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution X64MainMoves
  X64CheckerCallBytes X64PinObservation X64RomPairRun X64ReservedTrace X64FrontCallFrame
  X64FrontRun X64FrontRejectSource X64DriverFrontPair X64CheckASiblingRun
  X64InstallFoldRun X64DriverInstallFold X64InstallFoldSource
  X64ParCompactRun X64DriverParCompact X64CheckAResultSteps
  AguaL AguaLStatementContract AguaLCheckLoadedNames AguaLInstallSource AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution X64MainMoves
  X64CheckerCallBytes X64PinObservation X64RomPairRun X64ReservedTrace X64FrontCallFrame
  X64FrontRun X64FrontRejectSource X64DriverFrontPair X64CheckASiblingRun
  X64InstallFoldRun X64DriverInstallFold X64InstallFoldSource
  X64ParCompactRun X64DriverParCompact X64CheckAResultSteps
  AguaLStatementContract AguaLCheckLoadedNames AguaLInstallSource.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverCheckAReturn.
Local Opaque drive numericExecute checkResult checkOriginal AguaCheckerInlinedData0001
  walkContinuation secondDepth AguaL.ld64 AguaL.run.

Definition SameResult input pins final m :=
  checkResult input pins secondDepth = AguaL.Ok ([regs (machine final) RAX],m) /\
  checkOriginal input pins = AguaL.Ok ([regs (machine final) RAX],m).

Theorem checked_return b G input pins extra y bits prefix u rest m :
  Setup b G -> Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  drive numericExecute prefix y bits = Some (u,rest) ->
  ReturnReady b G input pins u m ->
  exists x final last,
    drive numericExecute 7 u rest = Some (final,last) /\
    drive numericExecute (prefix + 7) y bits = Some (final,last) /\
    Accepted b G m (machine u) final x /\
    U (regs (machine final) R14) <= 4611686018427366514 /\
    SameResult input pins final m.
Proof.
  intros SetupOk Fit Prefix Prior [At [Slot _] Source].
  destruct (result_transfer b G m u SetupOk At Slot rest) as (x & final & last & Steps & Result).
  exists x,final,last. split; [exact Steps|].
  split; [exact (drive_more numericExecute prefix 7 y bits u rest final last Prior Steps)|].
  split; [exact Result|]. split.
  - rewrite (ac_fuel _ _ _ _ _ _ Result). exact (fc_fuel _ _ _ _ _ At).
  - unfold compactValue in Source. rewrite (ac_load _ _ _ _ _ _ Result) in Source.
    change (CheckerReply input pins (AguaL.Ok ([add (W 9223372036854775808) x],m))) in Source.
    unfold SameResult. rewrite (ac_rax _ _ _ _ _ _ Result).
    exact (checked_reply input pins extra u _ Fit Prefix Source).
Qed.

Definition Stopped b input pins final :=
  pc final = exhaustedPC b \/
  exists e, e <> AguaL.OutOfFuel /\
    ((pc final = W (b + 1763547) /\ PlainError e) \/
     (pc final = W (b + 1763554) /\ e = AguaL.Aborted (regs (machine final) RBX))) /\
    checkResult input pins secondDepth = AguaL.Error e /\
    checkOriginal input pins = AguaL.Error e.

(** The nullary frontend calls are instances of the same physical
    stopping relation as the two calls with arguments. Align the error
    by its actual inlined result. *)
Lemma checked_stop b G input pins extra f args m s final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  SiblingStopped b G f args m s final ->
  (pc final = exhaustedPC b \/
    exists e, siblingInline f args m = AguaL.Error e /\ CheckerReply input pins (AguaL.Error e)) ->
  Stopped b input pins final.
Proof.
  intros Fit Prefix [_ Cases] [Fuel|(e & Err & Source)].
  - left. exact Fuel.
  - destruct Cases as [[PC [other [Inline [_ Plain]]]]|[[PC [AbortCase _]]|Fuel]].
    + rewrite Err in Inline. injection Inline as Same. subst other.
      right. exists e. split; [exact (proj1 Plain)|].
      split; [left; exact (conj PC Plain)|].
      exact (checked_error input pins extra s e Fit Prefix (proj1 Plain) Source).
    + rewrite Err in AbortCase. injection AbortCase as Same.
      assert (NotFuel : e <> AguaL.OutOfFuel) by (rewrite Same; discriminate).
      right. exists e. split; [exact NotFuel|].
      split; [right; exact (conj PC Same)|].
      exact (checked_error input pins extra s e Fit Prefix NotFuel Source).
    + left. exact Fuel.
Qed.

Lemma checked_front_halt b G input pins extra f m s final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  FrontHalt b G input pins f m s final -> Stopped b input pins final.
Proof.
  intros Fit Prefix [Stop Source].
  refine (checked_stop b G input pins extra f [] m s final Fit Prefix Stop _).
  destruct Source as [Fuel|(e & Err & Value)].
  - left. exact Fuel.
  - right. exists e. split; [exact Err|]. intros initial _. exact (Value initial).
Qed.

Lemma checked_fold_halt b G input pins extra u m s final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  FoldHalt b G input pins u m s final -> Stopped b input pins final.
Proof.
  intros Fit Prefix [Stop Source].
  refine (checked_stop b G input pins extra "install_fold_go" (foldInputs (machine u))
    m s final Fit Prefix Stop _).
  destruct Source as [Fuel|(e & _ & Err & Value)].
  - left. exact Fuel.
  - right. exists e. exact (conj Err Value).
Qed.

Lemma checked_compact_halt b G input pins extra u m s final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  CompactHalt b G input pins u m s final -> Stopped b input pins final.
Proof.
  intros Fit Prefix [Stop Source].
  refine (checked_stop b G input pins extra "par_compact" (compactInputs (machine u))
    m s final Fit Prefix Stop _).
  destruct Source as [Fuel|(e & _ & Err & Value)].
  - left. exact Fuel.
  - right. exists e. exact (conj Err Value).
Qed.
End X64DriverCheckAReturn.
