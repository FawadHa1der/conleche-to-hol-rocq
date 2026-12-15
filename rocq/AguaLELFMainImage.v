(** Lay out the embedded pins and the call site as two more checked
    slices. The checker payload and all prior metadata slices are
    unchanged. Bytes outside the six slices remain arbitrary. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CheckerELFBytes X64ELFMapping
  X64ELFContent X64ELFMainCall X64ExecutionBound X64NumericExecution
  X64CallHoare AguaLELFMainCall.
Import X64Words X64 X64CheckerELFBytes X64ELFMapping X64ELFContent
  X64ELFMainCall X64ExecutionBound X64NumericExecution X64CallHoare
  AguaLELFMainCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFMainImage.

Definition mainBytes other text pins :=
  checkerFileBytes (putSlice 1494948 mainCall (putSlice 12400 pins other)) text.

Lemma call_size : Z.of_nat (List.length mainCall) = 5.
Proof. reflexivity. Qed.
Local Opaque mainCall dynamic relas header.

Theorem main_slices other text pins :
  Z.of_nat (List.length text) = 1132694 ->
  Z.of_nat (List.length pins) = 1441908 ->
  MainFile (mainBytes other text pins) text pins.
Proof.
  intros Size Length. constructor; [apply checker_slices; exact Size|exact Size| | |exact Length];
    unfold FileAt, mainBytes, checkerFileBytes; cbn [octet extent].
  - rewrite call_size. split; [lia|]. split; [lia|]. intros i x Read.
    assert (Bound : (i < List.length mainCall)%nat).
    { apply nth_error_Some. rewrite Read. discriminate. }
    pose proof call_size. pose proof relas_length. pose proof header_length.
    rewrite put_before by lia. rewrite put_before by lia.
    rewrite put_after by lia. rewrite put_after by lia. now apply put_hit.
  - rewrite Length. split; [lia|]. split; [lia|]. intros i x Read.
    assert (Bound : (i < List.length pins)%nat).
    { apply nth_error_Some. rewrite Read. discriminate. }
    pose proof relas_length. pose proof header_length.
    rewrite put_before by lia. rewrite put_before by lia.
    rewrite put_after by lia. rewrite put_after by lia.
    rewrite put_before by lia. now apply put_hit.
Qed.

Theorem unchanged_bytes f text pins p :
  MainFile f text pins -> octet (mainBytes (octet f) text pins) p = octet f p.
Proof.
  intros [[_ Head Dyn Rels Code] _ Call Data _].
  unfold mainBytes, checkerFileBytes. cbn [octet].
  apply unchanged; [exact Dyn|]. apply unchanged; [exact Code|].
  apply unchanged; [exact Rels|]. apply unchanged; [exact Head|].
  apply unchanged; [exact Call|]. apply unchanged; [exact Data|reflexivity].
Qed.

Lemma drive_call bias d bits steps final rest :
  choose (numericExecute (State d (callPC bias))) bits =
    Some (State (callState d (returnPC bias)) (startPC bias),bits) ->
  drive numericExecute steps (State (callState d (returnPC bias)) (startPC bias)) bits =
    Some (final,rest) ->
  drive numericExecute (Datatypes.S steps) (State d (callPC bias)) bits = Some (final,rest).
Proof. intros Step Later. cbn [drive]. rewrite Step. exact Later. Qed.

End AguaLELFMainImage.
Print Assumptions AguaLELFMainImage.main_slices.
Print Assumptions AguaLELFMainImage.unchanged_bytes.
