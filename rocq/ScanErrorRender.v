(** Exact scanner error text from Scan/Types.lean and line-relative byte
    coordinates from ExportC.feedChunk/finishChunk and Stream.scanChunkGo. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanDecimalRender.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope string_scope.
Unset Implicit Arguments.
Module ScanErrorRender.
Definition describe tag := match tag with
  |expectedObject=>"expected a JSON object"
  |expectedKey=>"expected a key"
  |expectedColon=>"expected ':' after a key"
  |expectedComma=>"expected ',' or '}'"
  |expectedList=>"expected a JSON list"
  |unknownKey=>"unknown key"
  |duplicateKey=>"duplicate key"
  |missingKey=>"missing key"
  |mixedKeys=>"keys of two different record kinds in one line"
  |expectedNat=>"expected a decimal number"
  |expectedString=>"expected a JSON string"
  |expectedBool=>"expected true or false"
  |badEscape=>"unknown string escape"
  |badUtf8=>"string is not valid UTF-8"
  |badBinderInfo=>"unknown binderInfo"
  |badHints=>"malformed hints field"
  |badNatVal=>"malformed natVal literal"
  |trailing=>"trailing bytes after the record"
  |noProgress=>"a scanner made no progress" end.
Definition render tag offset :=
  (bytes(describe tag)++bytes" (byte "++ScanDecimalRender.reprBytes offset++bytes")")%list.
Definition indexedError{A}start(r:Result A):option Bytes := match r with
  |Success _ _=>None|Failure tag position=>Some(render tag(position-start))end.
Definition listError{A}(input:Bytes)(r:NRes A):option Bytes := match r with
  |ok _ _=>None|err tag rest=>Some(render tag(List.length input-List.length rest))end.
Theorem line_relative A b start(r:Result A) :
  (match r with Success _ _=>True|Failure _ pos=>pos<=List.length b end) ->
  listError(skipn start b)(erase b r)=indexedError start r.
Proof.
  destruct r as[v pos|tag pos];intro Bound;[reflexivity|].
  unfold listError,indexedError,erase;rewrite !length_skipn.
  replace(List.length b-start-(List.length b-pos))with(pos-start)by lia;reflexivity.
Qed.
Theorem description_ascii tag : Forall(fun c=>c<128)(bytes(describe tag)).
Proof. destruct tag;vm_compute;repeat(apply Forall_cons;[lia|]);apply Forall_nil. Qed.
Theorem rendered_bytes tag offset : Forall(fun c=>c<256)(render tag offset).
Proof.
  unfold render;repeat rewrite Forall_app;split;[|split;[|split]].
  - eapply Forall_impl with(P:=fun c=>c<128);[intros c H;lia|apply description_ascii].
  - vm_compute;repeat(apply Forall_cons;[lia|]);apply Forall_nil.
  - rewrite ScanDecimalRender.repr_bytes.
    eapply Forall_impl with(P:=fun c=>48<=c<=57);[intros c H;lia|apply ScanDecimalRender.digits_range].
  - vm_compute;repeat(apply Forall_cons;[lia|]);apply Forall_nil.
Qed.
Theorem decimal_offset_exact offset :
  ScanDecimalRender.value(ScanDecimalRender.reprBytes offset)=offset.
Proof. apply ScanDecimalRender.repr_value. Qed.
Example bad_hints_offset_12 : render badHints 12=bytes"malformed hints field (byte 12)".
Proof. vm_compute;reflexivity. Qed.
Example byte_zero_still_has_digit : render badEscape 0=bytes"unknown string escape (byte 0)".
Proof. vm_compute;reflexivity. Qed.
End ScanErrorRender.
Print Assumptions ScanErrorRender.line_relative.
Print Assumptions ScanErrorRender.rendered_bytes.
