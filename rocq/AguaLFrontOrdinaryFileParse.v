(** Executable direct scanning constructs the ordinary-declaration source
    history, including exact blank/newline/EOF behavior and declaration kind. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural
 AguaLFrontOrdinaryFileRecord AguaLFrontOrdinaryFileInput.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontOrdinaryFileRecord AguaLFrontOrdinaryFileInput.
Unset Implicit Arguments.
Module AguaLFrontOrdinaryFileParse.
Fixpoint scanOrdinaryFileInput fuel input cursor:option(list ordinaryFileRecord):=match fuel with
|0=>None
|S fuel=>if List.length input<=?cursor then Some[]else
 match ScanFastLineNatural.scanLineFwd input cursor with
 |Success line ending=>match ordinaryFileRecordOf line with
   |None=>None|Some record=>if ending=?0 then Some[record]else
     match scanOrdinaryFileInput fuel input ending with None=>None|Some rest=>Some(record::rest)end end
 |_=>None end
end.
Theorem scan_ordinary_file_input_sound fuel input cursor records:
 scanOrdinaryFileInput fuel input cursor=Some records->OrdinaryFileInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanOrdinaryFileInput];destruct(List.length input<=?cursor)eqn:Done.
 - intro Read;injection Read as Same;subst records;apply OrdinaryFileInputDone,Nat.leb_le;exact Done.
 - apply Nat.leb_gt in Done.
   destruct(ScanFastLineNatural.scanLineFwd input cursor)as[line ending|error position]eqn:Parsed;[|discriminate].
   destruct(ordinaryFileRecordOf line)as[record|]eqn:Decoded;[|discriminate].
   destruct(ordinary_file_record_of line record Decoded)as[Same Allowed];rewrite <-Same in Parsed.
   destruct(ending=?0)eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst ending;intro Read;injection Read as Values;subst records;apply OrdinaryFileInputEof;assumption.
   + destruct(scanOrdinaryFileInput fuel input ending)as[rest|]eqn:Rest;[|discriminate].
     intro Read;injection Read as Values;subst records;apply OrdinaryFileInputNext with(ending:=ending).
     * exact Done.
     * apply Nat.eqb_neq;exact Zero.
     * exact Allowed.
     * exact Parsed.
     * apply IH;exact Rest.
Qed.
End AguaLFrontOrdinaryFileParse.
Print Assumptions AguaLFrontOrdinaryFileParse.scan_ordinary_file_input_sound.
