(** Executable direct scanning constructs the complete declaration source
    history, including exact blank/newline/EOF behavior and declaration kind. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural
 AguaLFrontAllFileRecord AguaLFrontAllFileInput.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontAllFileRecord AguaLFrontAllFileInput.
Unset Implicit Arguments.
Module AguaLFrontAllFileParse.
Fixpoint scanAllFileInput fuel input cursor:option(list allFileRecord):=match fuel with
|0=>None
|S fuel=>if List.length input<=?cursor then Some[]else
 match ScanFastLineNatural.scanLineFwd input cursor with
 |Success line ending=>match allFileRecordOf line with
   |None=>None|Some record=>if ending=?0 then Some[record]else
     match scanAllFileInput fuel input ending with None=>None|Some rest=>Some(record::rest)end end
 |_=>None end
end.
Theorem scan_all_file_input_sound fuel input cursor records:
 scanAllFileInput fuel input cursor=Some records->AllFileInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanAllFileInput];destruct(List.length input<=?cursor)eqn:Done.
 - intro Read;injection Read as Same;subst records;apply AllFileInputDone,Nat.leb_le;exact Done.
 - apply Nat.leb_gt in Done.
   destruct(ScanFastLineNatural.scanLineFwd input cursor)as[line ending|error position]eqn:Parsed;[|discriminate].
   destruct(allFileRecordOf line)as[record|]eqn:Decoded;[|discriminate].
   pose proof(all_file_record_of line record Decoded)as Same;rewrite <-Same in Parsed.
   destruct(ending=?0)eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst ending;intro Read;injection Read as Values;subst records;apply AllFileInputEof;assumption.
   + destruct(scanAllFileInput fuel input ending)as[rest|]eqn:Rest;[|discriminate].
     intro Read;injection Read as Values;subst records;apply AllFileInputNext with(ending:=ending).
     * exact Done.
     * apply Nat.eqb_neq;exact Zero.
     * exact Parsed.
     * apply IH;exact Rest.
Qed.
End AguaLFrontAllFileParse.
Print Assumptions AguaLFrontAllFileParse.scan_all_file_input_sound.
