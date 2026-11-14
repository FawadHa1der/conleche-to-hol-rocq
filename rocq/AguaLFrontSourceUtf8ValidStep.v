(** The library's checked single-character step preserves or rejects
    precisely the full source UTF8 validity of the remaining bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Scan ScanUtf8List.
Import ListNotations.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8ValidStep.
Theorem source_valid_step input : Forall(fun c=>c<256)input -> input<>[] ->
  Scan.validUTF8 input=match ScanUtf8List.step input with
    |None=>false|Some(cp,size)=>Scan.validUTF8(skipn size input)end.
Proof.
  intros Bytes Nonempty;destruct input as[|a rest];[contradiction|].
  unfold Scan.validUTF8;rewrite ScanUtf8List.scan_step by exact Bytes;unfold ScanUtf8List.resume.
  destruct(ScanUtf8List.step(a::rest))as[[cp size]|];[destruct(Scan.decodeUTF8(skipn size(a::rest)))|];reflexivity.
Qed.
Print Assumptions source_valid_step.
End AguaLFrontSourceUtf8ValidStep.
