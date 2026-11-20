(** Executable extraction of the seven fragment using the original direct
    scanner. Successful extraction constructs the loop's source premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout
 AguaLFrontSevenSourceState AguaLFrontSevenInput.
Import ListNotations ScanTypes ScanCursorResult AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLFrontSevenSourceState AguaLFrontSevenInput.
Unset Implicit Arguments.
Module AguaLFrontSevenParse.
Definition sevenRecordOf record:=match record with
|ERBvar n=>Some(SevenBvar n)|ERSort u=>Some(SevenSort u)
|ERApp a b=>Some(SevenPacked PApp a b)|ERLam a b=>Some(SevenPacked PLam a b)
|ERForall a b=>Some(SevenPacked PForall a b)|ERLet a b c=>Some(SevenTriple TLet a b c)|ERProj a b c=>Some(SevenTriple TProj a b c)|_=>None end.
Theorem seven_record_of record seven:sevenRecordOf record=Some seven->sevenScanRecord seven=record.
Proof. destruct record;cbn[sevenRecordOf];try discriminate;intro Read;injection Read as Same;subst seven;reflexivity. Qed.
Fixpoint scanSevenInput fuel input cursor:option(list(nat*sevenExprRecord)):=match fuel with
|0=>None
|S fuel=>if List.length input<=?cursor then Some[]else
 match ScanFastLineNatural.scanLineFwd input cursor with
 |Success(LRExpr i record)ending=>match sevenRecordOf record with
   |None=>None|Some seven=>if ending=?0 then Some[(i,seven)]else
     match scanSevenInput fuel input ending with None=>None|Some rest=>Some((i,seven)::rest)end end
 |_=>None end
end.
Theorem scan_seven_input_sound fuel input cursor records:
 scanSevenInput fuel input cursor=Some records->SevenInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanSevenInput];destruct(List.length input<=?cursor)eqn:Done.
 - intro Read;injection Read as Same;subst records;apply SevenInputDone,Nat.leb_le;exact Done.
 - destruct(ScanFastLineNatural.scanLineFwd input cursor)as[line ending|error position]eqn:Parsed;[|discriminate].
   destruct line as[i name|i level|i record|decl| | ];try discriminate.
   destruct(sevenRecordOf record)as[seven|]eqn:Seven;[|discriminate].
   pose proof(seven_record_of record seven Seven)as Same;rewrite <-Same in Parsed.
   destruct(ending=?0)eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst ending;intro Read;injection Read as Values;subst records;apply SevenInputEof;exact Parsed.
   + destruct(scanSevenInput fuel input ending)as[rest|]eqn:Rest;[|discriminate].
     intro Read;injection Read as Values;subst records;apply SevenInputNext with(ending:=ending).
     * apply Nat.eqb_neq;exact Zero.
     * exact Parsed.
     * apply IH;exact Rest.
Qed.
End AguaLFrontSevenParse.
Print Assumptions AguaLFrontSevenParse.scan_seven_input_sound.
