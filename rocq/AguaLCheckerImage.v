(** The concrete text of the pinned checker. The bytes are the linked
    rows of the same chunks checked by X64CheckerLink. The caller supplies
    the mapped bytes, a separated ABI footprint and the actual ABI call.
    No static Host, branch table or abstract execution premise is needed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64SizedHost
  X64LinkedBlocks X64LoadedExecution X64DecodeChecker X64TextImage
  X64RebaseImage X64CheckerLink AguaLAbiCall AguaLLoadedDriver AguaLImageDriver.
Import X64Words X64 X64SetupStoreBytes X64SizedHost X64LinkedBlocks
  X64LoadedExecution X64DecodeChecker X64TextImage X64RebaseImage
  AguaLAbiCall AguaLLoadedDriver AguaLImageDriver.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckerImage.

Definition checkerText := imageBytes checkerBlocks.
Definition checkerProgram := sizedProgram checkerBlocks.

Local Lemma extent_from_end n : 1500476 + n = 2633170 -> n = 1132694.
Proof. lia. Qed.

Theorem checker_extent : Z.of_nat (List.length checkerText) = 1132694.
Proof.
  exact (extent_from_end _ (proj2 checker_index)).
Qed.

Theorem checker_linked : LinkedChecker 1500476 checkerBlocks.
Proof.
  constructor; [exact checker_parsed|exact (proj1 checker_index)|discriminate|].
  rewrite (proj2 checker_index). reflexivity.
Qed.

Theorem checker_start bias :
  sizedLabels (1500476 + bias) checkerProgram "ca_start"%string = W (1675062 + bias).
Proof.
  refine (rebase_label _ _ _ _ bias checker_entry _).
  intro E. apply (f_equal U) in E. rewrite !U_W in E. discriminate.
Qed.

Theorem checker_execution bias base size ip pp sp input pins target original :
  0 <= bias -> 2633170 + bias < wordModulus ->
  BytesAt (dmem original) (W (1500476 + bias)) checkerText ->
  TextApart (1500476 + bias) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  LoadedEventually (sizedLabels (1500476 + bias) checkerProgram)
    (checkerDecode (sizedExecutable (1500476 + bias) checkerProgram))
    (PhysicalReturn (textImage (1500476 + bias) checkerText)
      base size ip pp sp input pins original target)
    (State original (W (1675062 + bias))).
Proof.
  intros Low High Present Apart Call.
  assert (Lo : 0 <= 1500476 + bias) by lia.
  assert (Hi : 1500476 + bias + Z.of_nat (List.length checkerText) < wordModulus).
  { rewrite checker_extent. lia. }
  rewrite <- (checker_start bias).
  exact (relocated_driver 1500476 checkerBlocks bias base size ip pp sp input pins target original
    checker_linked Lo Hi Present Apart Call).
Qed.

End AguaLCheckerImage.
Print Assumptions AguaLCheckerImage.checker_linked.
Print Assumptions AguaLCheckerImage.checker_execution.
