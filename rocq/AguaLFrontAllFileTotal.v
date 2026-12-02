(** Every scanner line constructor has an all-kinds frontend record.
    No syntactically successful line is excluded by a fragment predicate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes AguaLFrontAllFileRecord.
Import ListNotations ScanTypes AguaLFrontAllFileRecord.
Unset Implicit Arguments.
Module AguaLFrontAllFileTotal.
Theorem record_total line:exists record,allFileRecordOf line=Some record.
Proof.
 destruct line as[i name|i level|i expression|declaration| |];try destruct expression;
 eexists;reflexivity.
Qed.
Theorem line_represented line:exists record,allFileScanLine record=line.
Proof.
 destruct(record_total line)as[record Decode];exists record;apply all_file_record_of;exact Decode.
Qed.
End AguaLFrontAllFileTotal.
Print Assumptions AguaLFrontAllFileTotal.record_total.
