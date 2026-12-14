(** Fetch from the evolving *data* memory in the actual generated
    driver theorem. The local decoding premises concern the loaded
    instruction bytes. They say nothing about which branches are taken,
    whether the source terminates successfully or which value it returns. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CodeOverlay
  X64LoadedExecution X64AbiOverlay AguaLAbiLayout AguaLAbiCall AguaLAbiSequential
  AguaLTrampolineExit AguaLDriverSource AguaLReturnedOverlay X64Artifact
  AguaLCheckerGuarded AguaCheckerTable AguaCheckerCompleteDriverExecution AguaCheckerDriverAcceptance.
Import ListNotations X64Words X64 X64Parse X64Layout X64CodeOverlay
  X64LoadedExecution X64AbiOverlay AguaLAbiLayout AguaLAbiCall AguaLAbiSequential
  AguaLTrampolineExit AguaLDriverSource AguaLReturnedOverlay AguaLCheckerGuarded.
Unset Implicit Arguments.
Module AguaLLoadedDriver.

Definition PhysicalReturn image base size ip pp sp input pins original target s :=
  LoadedImage image (dmem (machine s)) /\
  ReturnedAt (DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins)) sp original target
    (checkerDriverResult input pins) s /\
  (regs (machine s) RDX = W 0 -> regs (machine s) RAX = checkerAccept ->
    CheckerDriverSourceAccepts input pins) /\
  (regs (machine s) RDX <> W 1 -> CheckerFits size input pins).

Theorem loaded_driver (h : Host (code checkerFile)) image decode base size ip pp sp input pins target original :
  ImageEncoding image decode (hostExecutable h) ->
  LoadedImage image (dmem original) ->
  AbiImageApart image base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  LoadedEventually (labels (hostExecutable h)) decode
    (PhysicalReturn image base size ip pp sp input pins original target)
    (State original (labels (hostExecutable h) "ca_start"%string)).
Proof.
  intros Encoding Loaded Apart Call.
  pose proof (abi_hidden image base size ip pp sp input pins target original Call Apart) as Logical.
  pose proof (guarded_execution h base size ip pp sp input pins target
    (hidden image original) Logical) as Static.
  eapply loaded_from_hidden; [exact Encoding|exact Loaded| |exact Static].
  intros s t [Return Guard] Frame.
  pose proof (returned_overlay image _ sp (hidden image original) original target _ s t
    (hidden_overlay image original Loaded) Frame Return) as Physical.
  split.
  - exact (overlay_loaded _ _ _ (proj2 (proj2 (proj2 (proj2 Frame))))).
  - split; [exact Physical|].
    split.
    + exact (checker_driver_acceptance_observation base ip pp sp input pins original target t Physical).
    + rewrite <- (proj1 (proj2 Frame)). exact Guard.
Qed.

End AguaLLoadedDriver.
Print Assumptions AguaLLoadedDriver.loaded_driver.
