(** Executable extraction of the eight fragment using the original direct
    scanner. Successful extraction constructs the loop's source premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout
 AguaLFrontEightSourceState AguaLFrontEightInput AguaLFrontSevenParse.
Import ListNotations ScanTypes ScanCursorResult AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLFrontEightSourceState AguaLFrontEightInput AguaLFrontSevenParse.
Unset Implicit Arguments.
Module AguaLFrontEightParse.
Definition eightRecordOf record:=match record with
|ERConst name us=>Some(EightConst name us)
|_=>option_map EightEarlier(AguaLFrontSevenParse.AguaLFrontSevenParse.sevenRecordOf record) end.
Theorem eight_record_of record eight:eightRecordOf record=Some eight->eightScanRecord eight=record.
Proof. destruct record;cbn[eightRecordOf AguaLFrontSevenParse.AguaLFrontSevenParse.sevenRecordOf option_map];try discriminate;
 intro Read;injection Read as Same;subst eight;reflexivity. Qed.
Fixpoint scanEightInput fuel input cursor:option(list(nat*eightExprRecord)):=match fuel with
|0=>None
|S fuel=>if List.length input<=?cursor then Some[]else
 match ScanFastLineNatural.scanLineFwd input cursor with
 |Success(LRExpr i record)ending=>match eightRecordOf record with
   |None=>None|Some eight=>if ending=?0 then Some[(i,eight)]else
     match scanEightInput fuel input ending with None=>None|Some rest=>Some((i,eight)::rest)end end
 |_=>None end
end.
Theorem scan_eight_input_sound fuel input cursor records:
 scanEightInput fuel input cursor=Some records->EightInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanEightInput];destruct(List.length input<=?cursor)eqn:Done.
 - intro Read;injection Read as Same;subst records;apply EightInputDone,Nat.leb_le;exact Done.
 - destruct(ScanFastLineNatural.scanLineFwd input cursor)as[line ending|error position]eqn:Parsed;[|discriminate].
   destruct line as[i name|i level|i record|decl| | ];try discriminate.
   destruct(eightRecordOf record)as[eight|]eqn:Eight;[|discriminate].
   pose proof(eight_record_of record eight Eight)as Same;rewrite <-Same in Parsed.
   destruct(ending=?0)eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst ending;intro Read;injection Read as Values;subst records;apply EightInputEof;exact Parsed.
   + destruct(scanEightInput fuel input ending)as[rest|]eqn:Rest;[|discriminate].
     intro Read;injection Read as Values;subst records;apply EightInputNext with(ending:=ending).
     * apply Nat.eqb_neq;exact Zero.
     * exact Parsed.
     * apply IH;exact Rest.
Qed.
End AguaLFrontEightParse.
Print Assumptions AguaLFrontEightParse.scan_eight_input_sound.
