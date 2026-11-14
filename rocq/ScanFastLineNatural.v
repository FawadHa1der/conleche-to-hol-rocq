(** Direct Fast.scanLineFwd with the proved concrete grouped line loop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanFastLineLoop ScanCursorLineForward.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanFastLineNatural.
Definition scanLineFwd(b:Bytes)(i:nat):Result LineRec:=
 let s:=ScanCursor.skipWs b i in
 if ScanCursor.byteAt b s=?10 then Success LRBlank(s+1)
 else if length b<=?s then Success LRBlank 0
 else if negb(ScanCursor.byteAt b s=?123)then Failure expectedObject s else
 match ScanFastLineLoop.scanLineLoop b(s+1)true 0 0 LPAbsent with
 |Failure tag position=>Failure tag position
 |Success value j=>let p:=ScanCursor.skipWs b j in
   if ScanCursor.byteAt b p=?10 then Success value(p+1)
   else if length b<=?p then Success value 0 else Failure trailing p end.
Theorem refines:forall b i,ScanCursorLineForward.eraseLine b(scanLineFwd b i)=Scan.naiveLine(skipn i b).
Proof.
 intros b i;change(ScanCursorLineForward.eraseLine b
 (ScanCursorLineForward.scanLineFwd(fun b i=>ScanFastLineLoop.scanLineLoop b i true 0 0 LPAbsent)b i)=Scan.naiveLine(skipn i b)).
 apply ScanCursorLineForward.refines;intros;apply ScanFastLineLoop.refines;lia.
Qed.
End ScanFastLineNatural.
Print Assumptions ScanFastLineNatural.refines.
