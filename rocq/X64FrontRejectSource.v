(** Unfold the real inlined "check" at the source depth already used
    by the prefix. The source state parameter of pinsEntry looks only
    at RDI. Give it the actual zero selected by generated_check_mode_three.
    This is a pure source lemma, with no reachability claim for the
    auxiliary argument record and no change to the execution stream. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RomPairRun X64PinObservation
  AguaL AguaLModeDispatch AguaLCheckModeThree AguaLCheckModeProgram
  AguaLCheckLoadedCapacity AguaLCheckLoadedPins AguaLCheckLoadedPresize
  AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLInlineRun AguaLAbiLayout AguaLAbiBinaryCode
  AguaCheckerInlinedData AguaCheckerInlinedProgram AguaCheckerSourceProgram AguaCheckerInlineProgram.
Import ListNotations X64Words X64 X64RomPairRun X64PinObservation
  AguaLModeDispatch AguaLCheckModeThree AguaLCheckModeProgram
  AguaLCheckLoadedCapacity AguaLCheckLoadedPins AguaLCheckLoadedPresize
  AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLInlineRun AguaLAbiLayout AguaLAbiBinaryCode.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64FrontRejectSource.
Local Opaque abiFuelM AguaCheckerInlinedData0001 AguaCheckerInlinedProgram
  AguaCheckerSourceProgram AguaL.exec AguaL.run checkARest.

Lemma prefix_fuel :
  (List.length AguaCheckerInlinedData0001 <
    Datatypes.S (Datatypes.S secondDepth))%nat.
Proof.
  apply Nat2Z.inj_lt. unfold secondDepth.
  rewrite !Nat2Z.inj_succ, abi_fuel_binary, pin_rom_size.
  change (21375 < 4611686018427387905). lia.
Qed.

Local Opaque secondDepth.
Definition argument initial := State (setReg (machine initial) RDI (W 0)) (pc initial).

Lemma checked_capacity input pins initial k :
  checkResult input pins k =
    AguaL.mapResult firstResult
      (bodyResult (AguaL.exec AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S k))
        checkARest (pinsEntry input pins (argument initial)))).
Proof.
  pose proof (generated_check_mode_three (loaded input pins) eq_refl) as Select.
  unfold checkResult.
  rewrite (run_select_check_a _ _ _ Select), run_check_a_cap, run_loaded_capacity.
  reflexivity.
Qed.

Local Opaque loaded pinsEntry walkContinuation.
Lemma checked_walk input pins extra initial :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  checkResult input pins secondDepth =
    walkContinuation input pins (argument initial) secondDepth.
Proof.
  intros Fit Prefix.
  assert (Pass : pinDecision AguaCheckerInlinedData0001 pins
    (Datatypes.S (Datatypes.S secondDepth)) = Some true).
  { rewrite Prefix, decision_prefix, (proj2 (Nat.ltb_lt _ _) prefix_fuel). reflexivity. }
  assert (Bound : Z.of_nat (List.length (AguaL.bytes
    (AguaL.heap (pinsEntry input pins (argument initial))) 244)) < wordModulus)
    by (rewrite pinsEntry_bytes; exact Fit).
  rewrite (checked_capacity input pins initial secondDepth), check_a_pins.
  rewrite (pins_exec AguaCheckerInlinedProgram (Datatypes.S secondDepth) 21375
    AguaCheckerInlinedData0001 presizeRest (pinsEntry input pins (argument initial))
    pin_rom_size ltac:(unfold wordModulus; lia) Bound), pinsEntry_bytes, Pass.
  change (presizeContinuation input pins (argument initial) secondDepth =
    walkContinuation input pins (argument initial) secondDepth).
  rewrite presize_continuation, intern_continuation, checker_traversals. reflexivity.
Qed.

Definition checkOriginal input pins :=
  AguaL.run AguaCheckerSourceProgram
    (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S secondDepth))))
    "check" [] (loaded input pins).

Theorem rejected_program input pins extra (initial : state) m :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  (forall s, walkContinuation input pins s secondDepth = AguaL.Ok ([W 1],m)) ->
  checkResult input pins secondDepth = AguaL.Ok ([W 1],m) /\
  checkOriginal input pins = AguaL.Ok ([W 1],m).
Proof.
  intros Fit Prefix Return.
  pose proof (eq_trans (checked_walk input pins extra initial Fit Prefix)
    (Return (argument initial))) as Inline.
  split; [exact Inline|].
  pose proof (checker_inlined_run_ref (Datatypes.S (Datatypes.S (Datatypes.S secondDepth)))
    "check" [] (loaded input pins)) as Ref.
  change (RunRef (checkOriginal input pins) (checkResult input pins secondDepth)) in Ref.
  rewrite Inline in Ref. exact Ref.
Qed.
End X64FrontRejectSource.
