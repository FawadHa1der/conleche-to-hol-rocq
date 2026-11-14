(** Complete indexed UTF8 library loops. Their fuel is derived from remaining
    bytes; equality holds for every larger fuel and every byte input. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanCursor ScanUtf8Checked ScanUtf8List ScanUtf8Cursor ScanUtf8Size.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanUtf8Library.
Fixpoint decodeFuel fuel b i acc : option(list nat) := match fuel with
  | 0=>None
  | S fuel=>if i<?List.length b then
      match ScanUtf8Cursor.charAt b i with None=>None|Some cp=>
        decodeFuel fuel b(i+ScanUtf8Size.charSize cp)(acc++[cp])end
    else Some acc
  end.
Fixpoint validateFuel fuel b i : bool := match fuel with
  | 0=>false
  | S fuel=>if i<?List.length b then
      if ScanUtf8Cursor.validateAt b i then
        validateFuel fuel b(i+ScanUtf8Size.byteSize(ScanCursor.byteAt b i))
      else false
    else true
  end.
Definition decode b := decodeFuel(S(List.length b))b 0 [].
Definition validate b := validateFuel(S(List.length b))b 0.

Theorem decodeFuel_source fuel b i acc : Forall(fun c=>c<256)b -> List.length b-i<fuel ->
  decodeFuel fuel b i acc=option_map(app acc)(Scan.decodeUTF8(skipn i b)).
Proof.
  revert b i acc;induction fuel as[|fuel IH];intros b i acc Bytes Fuel;[lia|].
  cbn [decodeFuel];destruct(i<?List.length b)eqn:Inside.
  - apply Nat.ltb_lt in Inside;pose proof(ScanCursor.suffix_cons b i Inside)as Suffix.
    pose proof(ScanUtf8List.bytes_skipn i b Bytes)as TailBytes.
    rewrite Suffix in TailBytes;inversion TailBytes as[|? ? A Tail];subst.
    rewrite ScanUtf8Cursor.charAt_list,Suffix,ScanUtf8List.scan_step by exact TailBytes.
    unfold ScanUtf8List.resume.
    destruct(ScanUtf8List.step(ScanCursor.byteAt b i::skipn(S i)b))as[[cp n]|]eqn:Step;[|reflexivity].
    cbn [option_map fst].
    destruct(ScanUtf8Size.step_size(ScanCursor.byteAt b i)(skipn(S i)b)cp n A Step)as[Char Byte].
    rewrite Char,IH by (try exact Bytes;pose proof(ScanUtf8List.step_progress _ _ _ Step);lia).
    rewrite <-Suffix,skipn_skipn;replace(n+i)with(i+n)by lia.
    destruct(Scan.decodeUTF8(skipn(i+n)b));cbn [option_map];[|reflexivity].
    rewrite <-app_assoc;reflexivity.
  - apply Nat.ltb_ge in Inside;rewrite ScanCursor.suffix_end by exact Inside.
    cbn [Scan.decodeUTF8 option_map];rewrite app_nil_r;reflexivity.
Qed.
Theorem validateFuel_decode fuel b i acc : Forall(fun c=>c<256)b ->
  validateFuel fuel b i=ScanUtf8Checked.isSome(decodeFuel fuel b i acc).
Proof.
  revert b i acc;induction fuel as[|fuel IH];intros b i acc Bytes;[reflexivity|].
  cbn [decodeFuel validateFuel];destruct(i<?List.length b)eqn:Inside;[|reflexivity].
  rewrite ScanUtf8Cursor.validateAt_isSome,ScanUtf8Cursor.charAt_list.
  apply Nat.ltb_lt in Inside;pose proof(ScanCursor.suffix_cons b i Inside)as Suffix.
  pose proof(ScanUtf8List.bytes_skipn i b Bytes)as TailBytes.
  rewrite Suffix in TailBytes;inversion TailBytes as[|? ? A Tail];subst.
  rewrite Suffix;destruct(ScanUtf8List.step(ScanCursor.byteAt b i::skipn(S i)b))as[[cp n]|]eqn:Step;
    cbn [option_map fst ScanUtf8Checked.isSome];[|reflexivity].
  destruct(ScanUtf8Size.step_size(ScanCursor.byteAt b i)(skipn(S i)b)cp n A Step)as[Char Byte].
  rewrite Char,Byte;apply IH;exact Bytes.
Qed.
Theorem decode_source b : Forall(fun c=>c<256)b -> decode b=Scan.decodeUTF8 b.
Proof. intro B;unfold decode;rewrite decodeFuel_source by(try exact B;lia);cbn [skipn];destruct(Scan.decodeUTF8 b);reflexivity. Qed.
Theorem validate_source b : Forall(fun c=>c<256)b -> validate b=Scan.validUTF8 b.
Proof.
  intro B;unfold validate;rewrite(validateFuel_decode _ _ _ [] B),decodeFuel_source by(try exact B;lia).
  unfold Scan.validUTF8;cbn [skipn];destruct(Scan.decodeUTF8 b);reflexivity.
Qed.
End ScanUtf8Library.
Print Assumptions ScanUtf8Library.decode_source.
Print Assumptions ScanUtf8Library.validate_source.
