(** Source Stream.scanChunkGo and applyScanned, separated at the same
    byte cursor. Error strings are represented by the checked tag/offset form;
    the auxiliary scanner suffix is deliberately absent from ScanStop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes ScanCursorResult ScanFastLine ScanFastNewline ExportC ExportLocated ExportFastDriver.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ExportStreamScan.
Inductive Stop:=Tail(index:nat)|Error(tag:ErrTag)(offset:nat)|NoProgress.
Record Chunk:=mkChunk{records:list LineRec;stop:Stop}.
Fixpoint scanFuel width fuel b i acc:=match fuel with
 |0=>mkChunk acc(Tail i)
 |S fuel=>if i<?length b then match ScanFastLine.scanLineFwd width b i with
   |Failure tag position=>mkChunk acc(if ScanFastNewline.newlineFrom width b i then Error tag(position-i)else Tail i)
   |Success record j=>if j=?0 then mkChunk acc(Tail i)
     else if i<?j then scanFuel width fuel b j(acc++[record])
     else mkChunk(acc++[record])NoProgress end
   else mkChunk acc(Tail i)end.
Definition scanChunkGo width b i acc:=scanFuel width(length b-i)b i acc.
Definition scanChunk width b:=scanChunkGo width b 0[].
Fixpoint applyList st(rs:list LineRec)number:ExportLocated.Result(StateD*nat):=match rs with
 |[]=>inr(st,number)|r::rs=>match ExportFastDriver.applyRecord st(S number)r with
   |inl reason=>inl reason|inr next=>applyList next rs(S number)end end.
Definition finish st number stopped:ExportLocated.Result(StateD*nat*nat):=match stopped with
 |Tail i=>inr(st,number,i)
 |Error tag offset=>inl(ExportLocated.Located(S number)(Some offset)(ExportC.ScanFailure tag[]))
 |NoProgress=>inl(ExportLocated.Located number None(ExportC.ScanFailure noProgress[]))end.
Definition applyScanned st sc number:=match applyList st(records sc)number with
 |inl reason=>inl reason|inr(next,n)=>finish next n(stop sc)end.
Theorem scanFuel_irrelevant fuel1:forall fuel2 width b i acc,
 length b-i<=fuel1->length b-i<=fuel2->scanFuel width fuel1 b i acc=scanFuel width fuel2 b i acc.
Proof.
 induction fuel1 as[|fuel1 IH];intros fuel2 width b i acc Enough1 Enough2.
 - destruct fuel2 as[|fuel2];[reflexivity|];cbn[scanFuel].
   assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
 - destruct fuel2 as[|fuel2].
   + cbn[scanFuel];assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
   + cbn[scanFuel];destruct(i<?length b)eqn:Inside;[|reflexivity];apply Nat.ltb_lt in Inside.
     destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position];[|reflexivity].
     destruct(j=?0);[reflexivity|];destruct(i<?j)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;apply IH;lia.
Qed.
Theorem scan_source width b i acc:scanChunkGo width b i acc=
 if i<?length b then match ScanFastLine.scanLineFwd width b i with
 |Failure tag position=>mkChunk acc(if ScanFastNewline.newlineFrom width b i then Error tag(position-i)else Tail i)
 |Success record j=>if j=?0 then mkChunk acc(Tail i)
   else if i<?j then scanChunkGo width b j(acc++[record])
   else mkChunk(acc++[record])NoProgress end else mkChunk acc(Tail i).
Proof.
 unfold scanChunkGo at 1;rewrite(scanFuel_irrelevant(length b-i)(S(length b-i))width b i acc)by lia.
 cbn[scanFuel];destruct(i<?length b)eqn:Inside;[|reflexivity];apply Nat.ltb_lt in Inside.
 destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position];[|reflexivity].
 destruct(j=?0);[reflexivity|];destruct(i<?j)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance.
 apply scanFuel_irrelevant;lia.
Qed.
Theorem apply_append rs:forall st tail number,applyList st(rs++tail)number=
 match applyList st rs number with inl reason=>inl reason|inr(next,n)=>applyList next tail n end.
Proof.
 induction rs as[|r rs IH];intros st tail number;cbn[applyList app];[reflexivity|].
 destruct(ExportFastDriver.applyRecord st(S number)r)as[reason|next];[reflexivity|apply IH].
Qed.
End ExportStreamScan.
Print Assumptions ExportStreamScan.scan_source.
Print Assumptions ExportStreamScan.apply_append.
