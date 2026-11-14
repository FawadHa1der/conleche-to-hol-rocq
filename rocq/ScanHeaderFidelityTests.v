(** Source metadata parsing is deliberately structural, not a JSON validator. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorHeader.
Import ListNotations ScanTypes ScanCursorResult.
Example header_mixed_brackets_count_structurally :
  ScanCursorHeader.scanHeaderWord 256 [123;91;125;93]0=Success LPHeader 4.
Proof. rewrite ScanCursorHeader.word_refines by(cbn;lia);vm_compute;reflexivity. Qed.
Example header_string_bracket_is_ignored :
  ScanCursorHeader.scanHeaderWord 256 [123;34;125;34;125;99]0=Success LPHeader 5.
Proof. rewrite ScanCursorHeader.word_refines by(cbn;lia);vm_compute;reflexivity. Qed.
Example header_unknown_string_escape_is_structural :
  ScanCursorHeader.scanHeaderWord 256 [123;34;92;113;34;125]0=Success LPHeader 6.
Proof. rewrite ScanCursorHeader.word_refines by(cbn;lia);vm_compute;reflexivity. Qed.
Example header_newline_keeps_value_error_cursor :
  ScanCursorHeader.scanHeaderWord 256 [32;123;91;10;93;125]1=Failure expectedObject 1.
Proof. rewrite ScanCursorHeader.word_refines by(cbn;lia);vm_compute;reflexivity. Qed.
Example header_unclosed_string_keeps_value_error_cursor :
  ScanCursorHeader.scanHeaderWord 256 [32;123;34;125]1=Failure expectedObject 1.
Proof. rewrite ScanCursorHeader.word_refines by(cbn;lia);vm_compute;reflexivity. Qed.
