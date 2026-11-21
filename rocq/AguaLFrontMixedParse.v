(** Executable mixed input scanning constructs the complete source premise.
    No decoded payload or interpreter invocation is supplied by the caller. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural
 AguaLFrontMixedRecord AguaLFrontMixedInput AguaLFrontTenParse.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontMixedRecord AguaLFrontMixedInput AguaLFrontTenParse.
Unset Implicit Arguments.
Module AguaLFrontMixedParse.
Definition mixedRecordOf line:=match line with
|LRName i r=>Some(MixedName i r)|LRLevel i r=>Some(MixedLevel i r)
|LRExpr i r=>option_map(MixedExpr i)(tenRecordOf r)
|LRHeader=>Some MixedHeader|_=>None end.
Theorem mixed_record_of line record:mixedRecordOf line=Some record->mixedScanLine record=line.
Proof.
 destruct line;cbn[mixedRecordOf];try discriminate;try(intro Read;injection Read as Same;subst record;reflexivity).
 destruct(tenRecordOf r)as[ten|]eqn:Ten;[|discriminate].
 intro Read;injection Read as Same;subst record;cbn[mixedScanLine];rewrite(ten_record_of r ten Ten);reflexivity.
Qed.
Fixpoint scanMixedInput fuel input cursor:option(list mixedRecord):=match fuel with
|0=>None
|S fuel=>if List.length input<=?cursor then Some[]else
 match ScanFastLineNatural.scanLineFwd input cursor with
 |Success line ending=>match mixedRecordOf line with
   |None=>None|Some record=>if ending=?0 then Some[record]else
     match scanMixedInput fuel input ending with None=>None|Some rest=>Some(record::rest)end end
 |_=>None end
end.
Theorem scan_mixed_input_sound fuel input cursor records:
 scanMixedInput fuel input cursor=Some records->MixedInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanMixedInput];destruct(List.length input<=?cursor)eqn:Done.
 - intro Read;injection Read as Same;subst records;apply MixedInputDone,Nat.leb_le;exact Done.
 - destruct(ScanFastLineNatural.scanLineFwd input cursor)as[line ending|error position]eqn:Parsed;[|discriminate].
   destruct(mixedRecordOf line)as[record|]eqn:Decoded;[|discriminate].
   pose proof(mixed_record_of line record Decoded)as Same;rewrite <-Same in Parsed.
   destruct(ending=?0)eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst ending;intro Read;injection Read as Values;subst records;apply MixedInputEof;exact Parsed.
   + destruct(scanMixedInput fuel input ending)as[rest|]eqn:Rest;[|discriminate].
     intro Read;injection Read as Values;subst records;apply MixedInputNext with(ending:=ending).
     * apply Nat.eqb_neq;exact Zero.
     * exact Parsed.
     * apply IH;exact Rest.
Qed.
End AguaLFrontMixedParse.
Print Assumptions AguaLFrontMixedParse.scan_mixed_input_sound.
