(** The actual validation tail either rejects exactly an invalid character
    or advances within the supplied window preserving source UTF8 validity. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharInput
  AguaLFrontUtf8ValidCode AguaLFrontUtf8Advance AguaLFrontSourceUtf8Char
  AguaLFrontSourceUtf8ValidStep Scan ScanUtf8List.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharInput
  AguaLFrontUtf8ValidCode AguaLFrontUtf8Advance AguaLFrontSourceUtf8Char AguaLFrontSourceUtf8ValidStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8ValidTail.
Local Opaque word byte U W add sub.
Theorem source_utf8_valid_tail m index ending : U index<=U ending ->
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U ending+4<wordModulus ->
  match utf8ValidTailModel m index ending with
  |ValidDone value=>value=if Scan.validUTF8(frontRemaining m ending index)then W 1 else W 0
  |ValidNext next=>U index<=U next<=U ending /\
    Scan.validUTF8(frontRemaining m ending index)=Scan.validUTF8(frontRemaining m ending next)
  end.
Proof.
  intros Order End Room;unfold utf8ValidTailModel;destruct(U index<?U ending)eqn:Before.
  - apply Z.ltb_lt in Before;rewrite utf8_char_source_model by assumption;unfold sourceCharPair.
    pose proof(front_remaining_length m ending index Order End)as Length.
    assert(Nonempty:frontRemaining m ending index<>[])by(intro Empty;rewrite Empty in Length;cbn[List.length]in Length;lia).
    pose proof(source_valid_step(frontRemaining m ending index)(utf8_char_input_bound m index ending)Nonempty)as Valid.
    destruct(ScanUtf8List.step(frontRemaining m ending index))as[[cp size]|]eqn:Step;cbn[fst snd].
    + destruct(ScanUtf8List.step_progress _ cp size Step)as[Count Present].
      rewrite(utf8_size_nonzero size Count).
      assert(Advance:U index+Z.of_nat size<=U ending)by lia.
      split.
      * rewrite utf8_advance_unsigned by(pose proof(U_range ending);lia);lia.
      * rewrite front_remaining_advance by(pose proof(U_range ending);lia);rewrite Nat2Z.id;exact Valid.
    + rewrite eqb_refl,Valid;reflexivity.
  - apply Z.ltb_ge in Before;split;[lia|reflexivity].
Qed.
Print Assumptions source_utf8_valid_tail.
End AguaLFrontSourceUtf8ValidTail.
