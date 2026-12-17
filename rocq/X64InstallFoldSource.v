(** Project the check_a continuation into the generated check program.
    The prefix test is the same one used at the pin loop. A plain error
    or abort is also an error of the original program. Machine fuel
    exhaustion makes no claim about the original interpreter. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CheckerCallBytes X64PinObservation X64RomPairRun
  X64ReservedTrace X64FrontRejectSource X64DriverInstallFold X64InstallFoldRun
  X64CheckASiblingRun AguaL AguaLCheckLoadedCapacity AguaLCheckLoadedNames
  AguaLCheckLoadedFront AguaLInstallSource AguaLInlineRun AguaCheckerInlinedData
  AguaCheckerSourceProgram AguaCheckerInlinedProgram AguaCheckerInlineProgram.
Import ListNotations X64Words X64 X64CheckerCallBytes X64PinObservation X64RomPairRun
  X64ReservedTrace X64FrontRejectSource X64DriverInstallFold X64InstallFoldRun
  X64CheckASiblingRun AguaLCheckLoadedCapacity AguaLCheckLoadedNames
  AguaLCheckLoadedFront AguaLInstallSource AguaLInlineRun.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64InstallFoldSource.
Local Opaque secondDepth AguaL.run AguaCheckerInlinedData0001
  AguaCheckerSourceProgram AguaCheckerInlinedProgram walkContinuation.

Lemma checked_reply input pins extra (initial : state) r :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  CheckerReply input pins r ->
  checkResult input pins secondDepth = r /\ RunRef (checkOriginal input pins) r.
Proof.
  intros Fit Prefix Answer.
  pose proof (eq_trans (checked_walk input pins extra initial Fit Prefix)
    (Answer (argument initial) eq_refl)) as Inline.
  split; [exact Inline|].
  pose proof (checker_inlined_run_ref (Datatypes.S (Datatypes.S (Datatypes.S secondDepth)))
    "check" [] (loaded input pins)) as Ref.
  change (RunRef (checkOriginal input pins) (checkResult input pins secondDepth)) in Ref.
  rewrite Inline in Ref. exact Ref.
Qed.

Theorem checked_error input pins extra (initial : state) e :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  e <> AguaL.OutOfFuel -> CheckerReply input pins (AguaL.Error e) ->
  checkResult input pins secondDepth = AguaL.Error e /\ checkOriginal input pins = AguaL.Error e.
Proof.
  intros Fit Prefix NotFuel Answer.
  destruct (checked_reply input pins extra initial _ Fit Prefix Answer) as [Inline Ref].
  split; [exact Inline|]. destruct e; [exact (False_rect _ (NotFuel eq_refl))|exact Ref|exact Ref|exact Ref].
Qed.

Theorem checked_halt b G input pins extra u m s final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  FoldHalt b G input pins u m s final ->
  pc final = exhaustedPC b \/
  exists e, e <> AguaL.OutOfFuel /\ foldCall (regs (machine u) RAX) m = AguaL.Error e /\
    checkResult input pins secondDepth = AguaL.Error e /\ checkOriginal input pins = AguaL.Error e.
Proof.
  intros Fit Prefix [_ [Exhausted|(e & NotFuel & Err & Source)]].
  - left. exact Exhausted.
  - right. exists e. split; [exact NotFuel|]. split; [exact Err|].
    exact (checked_error input pins extra u e Fit Prefix NotFuel Source).
Qed.

Theorem checked_compact b G input pins extra u m :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  CompactReady b G input pins u m ->
  let r := onResult (compactCall (regs (machine u) RAX) (W 0) m) compactValue in
  checkResult input pins secondDepth = r /\ RunRef (checkOriginal input pins) r.
Proof.
  intros Fit Prefix [_ _ Source].
  exact (checked_reply input pins extra u _ Fit Prefix Source).
Qed.
End X64InstallFoldSource.
