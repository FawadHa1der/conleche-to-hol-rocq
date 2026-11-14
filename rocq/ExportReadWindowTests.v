(** Reader boundary regressions: exact unread buffers, carried partial lines,
    early EOF, a zero owner count, and an already-ended read request. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ExportReadWindow ExportSerialTrace.
Import ListNotations.
Module ExportReadWindowTests.
Example limit_stops_before_next_read:
 ExportReadWindow.run 1[][]false[[97;10;98];[99];[]]=
 Some(ExportReadWindow.mkWindow[[97;10]][98]false,[[99];[]]).
Proof. vm_compute;reflexivity. Qed.
Example carry_across_reads:
 ExportReadWindow.run 1[][120]false[[97];[98;10;99]]=
 Some(ExportReadWindow.mkWindow[[120;97;98;10]][99]false,[]).
Proof. vm_compute;reflexivity. Qed.
Example eof_after_complete_line:
 ExportReadWindow.run 2[][]false[[10];[]]=Some(ExportReadWindow.mkWindow[[10]][]true,[]).
Proof. vm_compute;reflexivity. Qed.
Example final_unterminated_tail:
 ExportReadWindow.run 2[][]false[[97];[]]=Some(ExportReadWindow.mkWindow[][97]true,[]).
Proof. vm_compute;reflexivity. Qed.
Example zero_count_does_not_read:
 ExportReadWindow.run 0[][97]false[[10]]=Some(ExportReadWindow.mkWindow[][97]false,[[10]]).
Proof. vm_compute;reflexivity. Qed.
Example already_ended_does_not_read:
 ExportReadWindow.run 2[][97]true[[10]]=Some(ExportReadWindow.mkWindow[][97]true,[[10]]).
Proof. vm_compute;reflexivity. Qed.
Example serial_eof_stops_input:ExportSerialTrace.input[[97];[];[98]]=[[97]].
Proof. reflexivity. Qed.
End ExportReadWindowTests.
