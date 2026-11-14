(** Direct Fast.lean application-object loop, checked through the reusable
    slot-control proof. The definition retains the actual source branches. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorObject ScanCursorObjectReaders.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorAppExpr.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen arg fn:nat):Result ExprRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)wantMember seen arg fn
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 3=?3)then Failure missingKey i
     else Success(ERApp fn arg)(S i)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen arg fn
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in
     let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else
     if v=?i then Failure expectedColon i else
     match ScanFastKey.keyAt b i(ke-(i+1))with
     |kArg=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 1)(ScanCursorWord.readNatAt b v e)fn
       else Failure noProgress i
     |kFn=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 2)arg(ScanCursorWord.readNatAt b v e)
       else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanAppExprLoop(b:Bytes)(i:nat)(wantMember:bool)(seen arg fn:nat):Result ExprRec:=
 loopFuel(length b-i)b i wantMember seen arg fn.
Definition scanAppExpr(b:Bytes)(i:nat):Result ExprRec:=
 if ScanCursor.byteAt b i=?123 then scanAppExprLoop b(S i)true 0 0 0 else Failure expectedObject i.
Definition fields(key:Key):option(ScanCursorObject.Slot(nat*nat)):=match key with
 |kArg=>Some(ScanCursorObject.slotOf 1 ScanCursorObjectReaders.natural(fun arg st=>(arg,snd st)))
 |kFn=>Some(ScanCursorObject.slotOf 2 ScanCursorObjectReaders.natural(fun fn st=>(fst st,fn)))
 |_=>None end.
Definition finish(st:nat*nat):ExprRec:=ERApp(snd st)(fst st).
Theorem fields_refine:ScanCursorObject.FieldsRefine fields Scan.appFields.
Proof.
 intro key;destruct key;cbn[fields Scan.appFields];try exact I.
 all: split;[reflexivity|intros;apply ScanCursorObject.slotOf_refines;apply ScanCursorObjectReaders.natural_refines].
Qed.
Theorem loop_spec:forall fuel b i want seen arg fn,
 loopFuel fuel b i want seen arg fn=
 ScanCursorObject.mapResult finish(ScanCursorObject.loopFuel fields 3 fuel b i want seen(arg,fn)).
Proof.
 induction fuel as[|fuel ih];intros b i want seen arg fn;[reflexivity|].
 cbn[loopFuel ScanCursorObject.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 3=?3));reflexivity]|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)));try reflexivity.
 all: cbn[fields ScanCursorObject.mask ScanCursorObject.read ScanCursorObject.slotOf ScanCursorObjectReaders.natural ScanCursorObject.mapResult].
 all: unfold ScanCursorObjectReaders.natural;cbn zeta.
 all: repeat match goal with|-context[if ?test then _ else _]=>
   destruct test;cbn[ScanCursorObject.mapResult fst snd]end;try reflexivity;apply ih.
Qed.
Theorem generic:forall b i,scanAppExpr b i=
 ScanCursorObject.mapResult finish(ScanCursorObject.scanObject fields 3(0,0)b i).
Proof.
 intros b i;unfold scanAppExpr,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanAppExpr b i)=Scan.naiveAppExpr(skipn i b).
Proof.
 intros b i;rewrite generic;unfold Scan.naiveAppExpr.
 apply ScanCursorObject.finished_refines;apply fields_refine.
Qed.
End ScanCursorAppExpr.
Print Assumptions ScanCursorAppExpr.refines.
