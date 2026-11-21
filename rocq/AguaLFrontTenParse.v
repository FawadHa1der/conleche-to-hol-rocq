(** Executable extraction of the ten fragment using the original direct
    scanner. Successful extraction constructs the loop's source premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout
 AguaLFrontTenSourceRecord AguaLFrontTenInput AguaLFrontEightParse.
Import ListNotations ScanTypes ScanCursorResult AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLFrontTenSourceRecord AguaLFrontTenInput AguaLFrontEightParse.
Unset Implicit Arguments.
Module AguaLFrontTenParse.
Definition tenRecordOf record:=match record with
|ERNatVal n=>Some(TenLiteral(AguaLArenaExprGraph.AguaLArenaExprGraph.ExprNat n))
|ERStrVal text=>Some(TenLiteral(AguaLArenaExprGraph.AguaLArenaExprGraph.ExprString text))
|_=>option_map TenEarlier(AguaLFrontEightParse.AguaLFrontEightParse.eightRecordOf record) end.
Theorem ten_record_of record ten:tenRecordOf record=Some ten->tenScanRecord ten=record.
Proof. destruct record;cbn[tenRecordOf AguaLFrontEightParse.AguaLFrontEightParse.eightRecordOf AguaLFrontSevenParse.AguaLFrontSevenParse.sevenRecordOf option_map];try discriminate;
 intro Read;injection Read as Same;subst ten;reflexivity. Qed.
Fixpoint scanTenInput fuel input cursor:option(list(nat*tenExprRecord)):=match fuel with
|0=>None
|S fuel=>if List.length input<=?cursor then Some[]else
 match ScanFastLineNatural.scanLineFwd input cursor with
 |Success(LRExpr i record)ending=>match tenRecordOf record with
   |None=>None|Some ten=>if ending=?0 then Some[(i,ten)]else
     match scanTenInput fuel input ending with None=>None|Some rest=>Some((i,ten)::rest)end end
 |_=>None end
end.
Theorem scan_ten_input_sound fuel input cursor records:
 scanTenInput fuel input cursor=Some records->TenInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanTenInput];destruct(List.length input<=?cursor)eqn:Done.
 - intro Read;injection Read as Same;subst records;apply TenInputDone,Nat.leb_le;exact Done.
 - destruct(ScanFastLineNatural.scanLineFwd input cursor)as[line ending|error position]eqn:Parsed;[|discriminate].
   destruct line as[i name|i level|i record|decl| | ];try discriminate.
   destruct(tenRecordOf record)as[ten|]eqn:Ten;[|discriminate].
   pose proof(ten_record_of record ten Ten)as Same;rewrite <-Same in Parsed.
   destruct(ending=?0)eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst ending;intro Read;injection Read as Values;subst records;apply TenInputEof;exact Parsed.
   + destruct(scanTenInput fuel input ending)as[rest|]eqn:Rest;[|discriminate].
     intro Read;injection Read as Values;subst records;apply TenInputNext with(ending:=ending).
     * apply Nat.eqb_neq;exact Zero.
     * exact Parsed.
     * apply IH;exact Rest.
Qed.
End AguaLFrontTenParse.
Print Assumptions AguaLFrontTenParse.scan_ten_input_sound.
