(** Complete direct Fast.scanLineFwd with modular indices and concrete pinned
    pure UTF8/string library implementations at every string-valued field. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorSkipWord
 ScanFastLineNatural ScanFastLineLoop ScanFastLibraryLineLoop ScanCursorLineForward ScanFastEscapeBounds.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanFastLine.
Definition scanLineFwd(width:nat)(b:Bytes)(i:nat):Result LineRec:=
 let s:=ScanCursorSkipWord.skipWs width b i in
 if ScanCursor.byteAt b s=?10 then Success LRBlank((s+1)mod width)
 else if length b<=?s then Success LRBlank 0
 else if negb(ScanCursor.byteAt b s=?123)then Failure expectedObject s else
 match ScanFastLibraryLineLoop.scanLineLoop width b((s+1)mod width)true 0 0 LPAbsent with
 |Failure tag position=>Failure tag position
 |Success value j=>let p:=ScanCursorSkipWord.skipWs width b j in
   if ScanCursor.byteAt b p=?10 then Success value((p+1)mod width)
   else if length b<=?p then Success value 0 else Failure trailing p end.
Theorem natural_refines:forall width b i,length b<width->Forall(fun c=>c<256)b->
 scanLineFwd width b i=ScanFastLineNatural.scanLineFwd b i.
Proof.
 intros width b i size bytes;unfold scanLineFwd,ScanFastLineNatural.scanLineFwd,ScanCursorSkipWord.skipWs.
 rewrite ScanCursorSkipWord.refines by assumption;fold ScanCursor.skipWs.
 set(s:=ScanCursor.skipWs b i).
 destruct(ScanCursor.byteAt b s=?10)eqn:newline.
 - apply Nat.eqb_eq in newline;assert(inside:s<length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite newline;discriminate).
   rewrite Nat.mod_small by lia;reflexivity.
 - destruct(length b<=?s)eqn:ended;[reflexivity|].
   apply Nat.leb_gt in ended;destruct(negb(ScanCursor.byteAt b s=?123));[reflexivity|].
   rewrite(Nat.mod_small(s+1)width)by lia.
   rewrite ScanFastLibraryLineLoop.natural_refines by assumption.
   destruct(ScanFastLineLoop.scanLineLoop b(s+1)true 0 0 LPAbsent);[|reflexivity].
   rewrite ScanCursorSkipWord.refines by assumption;fold ScanCursor.skipWs.
   set(p:=ScanCursor.skipWs b position).
   destruct(ScanCursor.byteAt b p=?10)eqn:next_newline;[|reflexivity].
   apply Nat.eqb_eq in next_newline;assert(inside:p<length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite next_newline;discriminate).
   rewrite Nat.mod_small by lia;reflexivity.
Qed.
Theorem refines:forall width b i,length b<width->Forall(fun c=>c<256)b->
 ScanCursorLineForward.eraseLine b(scanLineFwd width b i)=Scan.naiveLine(skipn i b).
Proof. intros;rewrite natural_refines by assumption;apply ScanFastLineNatural.refines. Qed.
Definition scanLine64(b:Bytes)(i:nat):=scanLineFwd(Nat.pow 2 64)b i.
Theorem word64_refines:forall b i,length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanCursorLineForward.eraseLine b(scanLine64 b i)=Scan.naiveLine(skipn i b).
Proof. apply refines. Qed.
Definition scanRecord(width:nat)(b:Bytes):Result LineRec:=
 match scanLineFwd width b 0 with
 |Success value 0=>Success value(length b)
 |Success _(S next)=>Failure trailing(S next)
 |Failure tag position=>Failure tag position end.
Theorem record_refines:forall width b,length b<width->Forall(fun c=>c<256)b->
 erase b(scanRecord width b)=Scan.scanRecord b.
Proof.
 intros width b size bytes;unfold scanRecord,Scan.scanRecord.
 pose proof(refines width b 0 size bytes)as reading;cbn[skipn]in reading;rewrite <-reading.
 destruct(scanLineFwd width b 0)as[value[|next]|tag position];cbn[ScanCursorLineForward.eraseLine erase];try reflexivity.
 rewrite skipn_all;reflexivity.
Qed.
End ScanFastLine.
Print Assumptions ScanFastLine.word64_refines.
Print Assumptions ScanFastLine.record_refines.
