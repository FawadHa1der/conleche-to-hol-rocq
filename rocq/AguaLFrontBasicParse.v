(** Executable extraction of the basic fragment using the original direct
    scanner. Successful extraction constructs the loop's source premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineNatural AguaLArenaExprPackedUpdate
 AguaLFrontBasicSourceState AguaLFrontBasicInput.
Import ListNotations ScanTypes ScanCursorResult AguaLArenaExprPackedUpdate AguaLFrontBasicSourceState AguaLFrontBasicInput.
Unset Implicit Arguments.
Module AguaLFrontBasicParse.
Definition basicRecordOf record:=match record with
|ERBvar n=>Some(BasicBvar n)|ERSort u=>Some(BasicSort u)
|ERApp a b=>Some(BasicPacked PApp a b)|ERLam a b=>Some(BasicPacked PLam a b)
|ERForall a b=>Some(BasicPacked PForall a b)|_=>None end.
Theorem basic_record_of record basic:basicRecordOf record=Some basic->basicScanRecord basic=record.
Proof. destruct record;cbn[basicRecordOf];try discriminate;intro Read;injection Read as Same;subst basic;reflexivity. Qed.
Fixpoint scanBasicInput fuel input cursor:option(list(nat*basicExprRecord)):=match fuel with
|0=>None
|S fuel=>if List.length input<=?cursor then Some[]else
 match ScanFastLineNatural.scanLineFwd input cursor with
 |Success(LRExpr i record)ending=>match basicRecordOf record with
   |None=>None|Some basic=>if ending=?0 then Some[(i,basic)]else
     match scanBasicInput fuel input ending with None=>None|Some rest=>Some((i,basic)::rest)end end
 |_=>None end
end.
Theorem scan_basic_input_sound fuel input cursor records:
 scanBasicInput fuel input cursor=Some records->BasicInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanBasicInput];destruct(List.length input<=?cursor)eqn:Done.
 - intro Read;injection Read as Same;subst records;apply BasicInputDone,Nat.leb_le;exact Done.
 - destruct(ScanFastLineNatural.scanLineFwd input cursor)as[line ending|error position]eqn:Parsed;[|discriminate].
   destruct line as[i name|i level|i record|decl| | ];try discriminate.
   destruct(basicRecordOf record)as[basic|]eqn:Basic;[|discriminate].
   pose proof(basic_record_of record basic Basic)as Same;rewrite <-Same in Parsed.
   destruct(ending=?0)eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst ending;intro Read;injection Read as Values;subst records;apply BasicInputEof;exact Parsed.
   + destruct(scanBasicInput fuel input ending)as[rest|]eqn:Rest;[|discriminate].
     intro Read;injection Read as Values;subst records;apply BasicInputNext with(ending:=ending).
     * apply Nat.eqb_neq;exact Zero.
     * exact Parsed.
     * apply IH;exact Rest.
Qed.
End AguaLFrontBasicParse.
Print Assumptions AguaLFrontBasicParse.scan_basic_input_sound.
