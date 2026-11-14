(** Direct pinned Frontend/ExportC.lean line feed and byte/chunk drivers.
    The scanner is the complete modular Fast implementation. Located failures
    retain the source line/column and tag; the stored suffix is auxiliary data.
    Fuel measures only the guarded increasing cursor, not a parsing budget. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes Scan ExportC ExportLocated ScanCursorResult
 ScanFastLine ScanFastNewline.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ExportFastDriver.
Definition scanError(b:Bytes)(i number:nat)(tag:ErrTag)(position:nat):ExportLocated.Failure:=
 ExportLocated.Located number(Some(position-i))(ExportC.ScanFailure tag(skipn position b)).
Definition applyRecord(st:StateD)(number:nat)(record:LineRec):ExportLocated.Result StateD:=
 match ExportC.applyLine st record with
 |inl reason=>inl(ExportLocated.Located number None reason)|inr next=>inr next end.
Definition applyFinalLine(width:nat)(st:StateD)(b:Bytes)(i number:nat):ExportLocated.Result StateD:=
 match ScanFastLine.scanLineFwd width b i with
 |Failure tag position=>inl(scanError b i number tag position)
 |Success record _=>applyRecord st number record end.
Fixpoint feedFuel(width fuel:nat)(st:StateD)(b:Bytes)(i number:nat):ExportLocated.Result(StateD*nat*nat):=
 match fuel with
 |0=>inr(st,number,i)
 |S fuel=>if i<?length b then
   match ScanFastLine.scanLineFwd width b i with
   |Failure tag position=>if ScanFastNewline.newlineFrom width b i then
     inl(scanError b i(S number)tag position)else inr(st,number,i)
   |Success record j=>if j=?0 then inr(st,number,i)else
     match applyRecord st(S number)record with
     |inl reason=>inl reason|inr next=>if i<?j then feedFuel width fuel next b j(S number)
       else inl(ExportLocated.Located(S number)None(ExportC.ScanFailure noProgress(skipn i b)))end end
   else inr(st,number,i)end.
Definition feedChunk width st b i number:=feedFuel width(length b-i)st b i number.
Definition finishChunk width b(r:ExportLocated.Result(StateD*nat*nat)):ExportLocated.Result StateD:=
 match r with
 |inl reason=>inl reason|inr((st,number),tail)=>if tail<?length b then
   applyFinalLine width st b tail(S number)else inr st end.
Definition parseBytesAt width b:ExportLocated.Result StateD:=
 if width<=?length b then inl ExportLocated.SizeFailure else
 finishChunk width b(feedChunk width StateD_init b 0 0).
Definition chunkStep width st carry number total(buffer:Bytes):ExportLocated.Result(StateD*Bytes*nat*nat):=
 if width<=?total+length buffer then inl ExportLocated.SizeFailure else
 let b:=match carry with []=>buffer|_=>carry++buffer end in
 match feedChunk width st b 0 number with
 |inl reason=>inl reason|inr((next,lineNo),tail)=>inr(next,skipn tail b,lineNo,total+length buffer)end.
Definition chunkFinish width st carry number:ExportLocated.Result StateD:=
 match carry with []=>inr st|_=>applyFinalLine width st carry 0(S number)end.
Fixpoint chunks width st carry number total(input:list Bytes):ExportLocated.Result StateD:=
 match input with
 |[]=>chunkFinish width st carry number
 |buffer::rest=>match chunkStep width st carry number total buffer with
   |inl reason=>inl reason|inr(((next,tail),lineNo),sum)=>chunks width next tail lineNo sum rest end end.
Definition parseChunksAt width input:=chunks width StateD_init[]0 0 input.
Definition parseBytes:=parseBytesAt ExportLocated.addressSpace.
Definition parseChunks:=parseChunksAt ExportLocated.addressSpace.
Theorem feedFuel_irrelevant:forall fuel1 fuel2 width st b i number,
 length b-i<=fuel1->length b-i<=fuel2->
 feedFuel width fuel1 st b i number=feedFuel width fuel2 st b i number.
Proof.
 induction fuel1 as[|fuel1 ih];intros fuel2 width st b i number enough1 enough2.
 - destruct fuel2 as[|fuel2];[reflexivity|];cbn[feedFuel].
   assert(outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite outside;reflexivity.
 - destruct fuel2 as[|fuel2].
   + cbn[feedFuel];assert(outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite outside;reflexivity.
   + cbn[feedFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
     apply Nat.ltb_lt in inside;destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position];[|reflexivity].
     destruct(j=?0);[reflexivity|];destruct(applyRecord st(S number)record)as[reason|next];[reflexivity|].
     destruct(i<?j)eqn:advance;[|reflexivity];apply Nat.ltb_lt in advance;apply ih;lia.
Qed.
Theorem feed_source:forall width st b i number,
 feedChunk width st b i number=
 if i<?length b then
   match ScanFastLine.scanLineFwd width b i with
   |Failure tag position=>if ScanFastNewline.newlineFrom width b i then
     inl(scanError b i(S number)tag position)else inr(st,number,i)
   |Success record j=>if j=?0 then inr(st,number,i)else
     match applyRecord st(S number)record with
     |inl reason=>inl reason|inr next=>if i<?j then feedChunk width next b j(S number)
       else inl(ExportLocated.Located(S number)None(ExportC.ScanFailure noProgress(skipn i b)))end end
   else inr(st,number,i).
Proof.
 intros width st b i number;unfold feedChunk at 1.
 rewrite(feedFuel_irrelevant(length b-i)(S(length b-i))width st b i number)by lia.
 cbn[feedFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside;destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position];[|reflexivity].
 destruct(j=?0);[reflexivity|];destruct(applyRecord st(S number)record)as[reason|next];[reflexivity|].
 destruct(i<?j)eqn:advance;[|reflexivity];apply Nat.ltb_lt in advance;apply feedFuel_irrelevant;lia.
Qed.
End ExportFastDriver.
Print Assumptions ExportFastDriver.feed_source.
