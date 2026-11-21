(** Executable source file parser accepts all mixed line forms and blank
    layout. A successful run constructs the finite source-loop invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural
 AguaLFrontMixedParse AguaLFrontFileRecord AguaLFrontFileInput.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontMixedParse AguaLFrontFileRecord AguaLFrontFileInput.
Unset Implicit Arguments.
Module AguaLFrontFileParse.
Definition fileRecordOf line:=match line with
|LRBlank=>Some FileBlank|_=>option_map FileMixed(mixedRecordOf line)end.
Theorem file_record_of line record:fileRecordOf line=Some record->fileScanLine record=line.
Proof.
 unfold fileRecordOf;destruct line as[i n|i u|i e|d| |];
 try(destruct(mixedRecordOf _)as[mixed|]eqn:Decoded;[|discriminate];intro Read;injection Read as Same;subst record;cbn[fileScanLine];apply mixed_record_of;exact Decoded).
 intro Read;injection Read as Same;subst record;reflexivity.
Qed.
Fixpoint scanFileInput fuel input cursor:option(list fileRecord):=match fuel with
|0=>None
|S fuel=>if List.length input<=?cursor then Some[]else
 match ScanFastLineNatural.scanLineFwd input cursor with
 |Success line ending=>match fileRecordOf line with
   |None=>None|Some record=>if ending=?0 then Some[record]else
     match scanFileInput fuel input ending with None=>None|Some rest=>Some(record::rest)end end
 |_=>None end
end.
Theorem scan_file_input_sound fuel input cursor records:
 scanFileInput fuel input cursor=Some records->FileInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanFileInput];destruct(List.length input<=?cursor)eqn:Done.
 - intro Read;injection Read as Same;subst records;apply FileInputDone,Nat.leb_le;exact Done.
 - apply Nat.leb_gt in Done.
   destruct(ScanFastLineNatural.scanLineFwd input cursor)as[line ending|error position]eqn:Parsed;[|discriminate].
   destruct(fileRecordOf line)as[record|]eqn:Decoded;[|discriminate].
   pose proof(file_record_of line record Decoded)as Same;rewrite <-Same in Parsed.
   destruct(ending=?0)eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst ending;intro Read;injection Read as Values;subst records;apply FileInputEof;assumption.
   + destruct(scanFileInput fuel input ending)as[rest|]eqn:Rest;[|discriminate].
     intro Read;injection Read as Values;subst records;apply FileInputNext with(ending:=ending).
     * exact Done.
     * apply Nat.eqb_neq;exact Zero.
     * exact Parsed.
     * apply IH;exact Rest.
Qed.
End AguaLFrontFileParse.
Print Assumptions AguaLFrontFileParse.scan_file_input_sound.
