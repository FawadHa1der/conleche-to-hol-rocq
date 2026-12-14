(** No external Host or assumed execution. The remaining static
    certificate obligations are widths and label layout, equality to
    the actual parsed assembly, and per-instruction decoding from the
    image. The physical ABI call and image separation are explicit. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Parse X64Layout X64SizedHost X64DecodeChecker
  X64SizedImage X64CodeOverlay X64LoadedExecution X64AbiOverlay X64Artifact
  AguaLAbiCall AguaLLoadedDriver.
Import X64 X64Parse X64Layout X64SizedHost X64DecodeChecker X64SizedImage
  X64CodeOverlay X64LoadedExecution X64AbiOverlay AguaLAbiCall AguaLLoadedDriver.
Unset Implicit Arguments.
Module AguaLDecodedDriver.

Theorem decoded_driver start xs image base size ip pp sp input pins target original :
  SizedLayout start xs -> sizedCode xs = code checkerFile ->
  DecodedRows (sizedLabels start xs) image start xs ->
  LoadedImage image (dmem original) ->
  AbiImageApart image base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  LoadedEventually (sizedLabels start xs) (checkerDecode (sizedExecutable start xs))
    (PhysicalReturn image base size ip pp sp input pins original target)
    (State original (sizedLabels start xs "ca_start"%string)).
Proof.
  intros Layout Code Decoded Loaded Apart Call.
  exact (loaded_driver (programHost (code checkerFile) start xs Layout Code)
    image (checkerDecode (sizedExecutable start xs)) base size ip pp sp input pins target original
    (sized_image_encoding start xs Layout image Decoded) Loaded Apart Call).
Qed.

End AguaLDecodedDriver.
Print Assumptions AguaLDecodedDriver.decoded_driver.
