(** Retain the caller instruction and stack images in the very same numeric
    execution as the checker return. No assumption about the memory
    after the call is required. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64SetupStoreBytes X64SizedHost
  X64LinkedBlocks X64LoadedExecution X64DecodeChecker X64TextImage X64AbiOverlay
  X64CheckerLink X64ExecutionBound X64NumericExecution AguaLAbiCall AguaLLoadedDriver
  AguaLDriverObservation AguaLProtectedImage AguaLCheckerImage AguaLNumericChecker.
Import X64Words X64 X64CodeOverlay X64SetupStoreBytes X64SizedHost X64LinkedBlocks X64LoadedExecution
  X64DecodeChecker X64TextImage X64AbiOverlay X64ExecutionBound X64NumericExecution
  AguaLAbiCall AguaLLoadedDriver AguaLDriverObservation AguaLProtectedImage
  AguaLCheckerImage AguaLNumericChecker.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLProtectedTriple.

Theorem protected_triple bias base size ip pp sp input pins target original pos xs addr ys extra :
  0 <= bias -> 2633170 + bias < wordModulus ->
  BytesAt (dmem original) (W (1500476 + bias)) checkerText ->
  TextApart (1500476 + bias) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  0 <= pos -> pos + Z.of_nat (List.length xs) < wordModulus ->
  BytesAt (dmem original) (W pos) xs ->
  TextApart pos (List.length xs)
    base size ip (List.length input) pp (List.length pins) sp ->
  0 <= addr -> addr + Z.of_nat (List.length ys) < wordModulus ->
  BytesAt (dmem original) (W addr) ys ->
  TextApart addr (List.length ys)
    base size ip (List.length input) pp (List.length pins) sp ->
  LoadedImage extra (dmem original) ->
  AbiImageApart extra base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  Terminates numericExecute
    (fun final => CheckerReturn bias base size ip pp sp input pins original target final /\
      BytesAt (dmem (machine final)) (W pos) xs /\
      BytesAt (dmem (machine final)) (W addr) ys /\
      LoadedImage extra (dmem (machine final)))
    (State original (W (1675062 + bias))).
Proof.
  intros Low High Code Apart Lo Hi Data Frame Left Right Stack Saved Known Away Call.
  assert (Start : 0 <= 1500476 + bias) by lia.
  assert (EndText : 1500476 + bias + Z.of_nat (List.length checkerText) < wordModulus).
  { rewrite checker_extent. lia. }
  pose proof (text_loaded _ _ _ Data) as First.
  pose proof (text_loaded _ _ _ Stack) as Second.
  pose proof (loaded _ _ _ First Second) as Pair.
  pose proof (loaded _ _ _ Pair Known) as Extra.
  pose proof (protected_driver 1500476 checkerBlocks bias base size ip pp sp input pins
    target original (overlay (overlay (textImage pos xs) (textImage addr ys)) extra) checker_linked Start EndText Code Apart Extra
    (apart _ _ _ _ _ _ _ _ _ (apart _ _ _ _ _ _ _ _ _ (text_apart _ _ _ _ _ _ _ _ _ Frame)
      (text_apart _ _ _ _ _ _ _ _ _ Saved)) Away) Call) as Run.
  rewrite <- (checker_start bias).
  refine (numeric_execution (sizedExecutable (1500476 + bias) checkerProgram) _ _ _ Run _).
  intros final [Loaded Rest].
  destruct (split_loaded _ _ _ _ (text_loaded _ _ _ Code) Extra Loaded)
    as [Preserved More].
  destruct (split_loaded _ _ _ _ Pair Known More) as [Both PreservedExtra].
  destruct (split_loaded _ _ _ _ First Second Both) as [Bytes Slots].
  split; [|exact (conj (text_retained _ _ _ Lo Hi Bytes)
    (conj (text_retained _ _ _ Left Right Slots) PreservedExtra))].
  split; [exact (conj Preserved Rest)|]. split.
  - exact (text_retained _ _ _ Start EndText Preserved).
  - exact (driver_verdict _ _ _ _ _ _ _ _ _ (proj1 Rest)).
Qed.

End AguaLProtectedTriple.
Print Assumptions AguaLProtectedTriple.protected_triple.
