(** Direct Fast.lean LetExpr loop, including validation of dropped fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBinderInfo ScanCursorBoolWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorLetExpr.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(bd:nat)(ty:nat)(vl:nat):Result ExprRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)wantMember seen bd ty vl
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 27=?27)then Failure missingKey i
     else Success(ERLet ty vl bd)(S i)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen bd ty vl
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in
     let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else
     if v=?i then Failure expectedColon i else
     match ScanFastKey.keyAt b i(ke-(i+1)) with
     |kBody=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 1)(ScanCursorWord.readNatAt b v e) ty vl else Failure noProgress i
     |kName=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 2)bd ty vl else Failure noProgress i
     |kNondep=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else
       match ScanCursorResult.scanBool b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 4)bd ty vl else Failure noProgress i end
     |kType=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 8)bd (ScanCursorWord.readNatAt b v e) vl else Failure noProgress i
     |kValue=>if negb(Nat.land seen 16=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 16)bd ty (ScanCursorWord.readNatAt b v e) else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanLetExprLoop(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(bd:nat)(ty:nat)(vl:nat):Result ExprRec:=
 loopFuel (length b-i)b i wantMember seen bd ty vl.
Definition scanLetExpr(b:Bytes)(i:nat):Result ExprRec:=
 if ScanCursor.byteAt b i=?123 then scanLetExprLoop b(S i)true 0 0 0 0 else Failure expectedObject i.
Definition fields(key:Key):option(ScanCursorObject.Slot(nat*nat*nat)):=match key with
 |kBody=>Some(ScanCursorObject.slotOf 1 ScanCursorObjectReaders.natural(fun x st=>let '(a,b,c):=st in(x,b,c)))
 |kName=>Some(ScanCursorObjectReaders.slotDrop 2 ScanCursorObjectReaders.natural)
 |kNondep=>Some(ScanCursorObjectReaders.slotDrop 4 ScanCursorResult.scanBool)
 |kType=>Some(ScanCursorObject.slotOf 8 ScanCursorObjectReaders.natural(fun x st=>let '(a,b,c):=st in(a,x,c)))
 |kValue=>Some(ScanCursorObject.slotOf 16 ScanCursorObjectReaders.natural(fun x st=>let '(a,b,c):=st in(a,b,x)))
 |_=>None end.
Definition finish(value:nat*nat*nat):ExprRec:=let '(bd,ty,vl):=value in ERLet ty vl bd.
Theorem fields_refine:ScanCursorObject.FieldsRefine fields Scan.letFields.
Proof.
 intro key;destruct key;cbn[fields Scan.letFields];try exact I.
 all: split;[reflexivity|intros;apply ScanCursorObject.slotOf_refines;
   first[apply ScanCursorObjectReaders.natural_refines|apply ScanCursorNatList.refines|apply ScanCursorBinderInfo.refines|apply ScanCursorResult.scanBool_refines]].
Qed.
Theorem loop_spec:forall fuel b i want seen bd ty vl,
 loopFuel fuel b i want seen bd ty vl=
 ScanCursorObject.mapResult finish(ScanCursorObject.loopFuel fields 27 fuel b i want seen(bd,ty,vl)).
Proof.
 induction fuel as[|fuel ih];intros b i want seen bd ty vl;[reflexivity|].
 cbn[loopFuel ScanCursorObject.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 27=?27));reflexivity]|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)));try reflexivity.
 all: cbn[fields ScanCursorObject.mask ScanCursorObject.read ScanCursorObject.slotOf ScanCursorObjectReaders.slotDrop ScanCursorObject.mapResult].
 all: try unfold ScanCursorObjectReaders.natural.
 all: try unfold ScanCursorBinderInfo.result.
 all: cbn zeta.
 all: repeat (match goal with
   |-context[if ?test then _ else _]=>destruct test
   | |-context[ScanCursorNatList.scanNatList ?b ?i]=>destruct(ScanCursorNatList.scanNatList b i)
   | |-context[ScanCursorResult.scanBool ?b ?i]=>destruct(ScanCursorResult.scanBool b i)
   end;cbn[ScanCursorObject.mapResult fst snd]);try reflexivity;apply ih.
Qed.
Theorem generic:forall b i,scanLetExpr b i=
 ScanCursorObject.mapResult finish(ScanCursorObject.scanObject fields 27(0,0,0)b i).
Proof.
 intros b i;unfold scanLetExpr,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanLetExpr b i)=Scan.naiveLetExpr(skipn i b).
Proof.
 intros b i;rewrite generic;unfold Scan.naiveLetExpr.
 apply ScanCursorObject.finished_refines;apply fields_refine.
Qed.
End ScanCursorLetExpr.
Print Assumptions ScanCursorLetExpr.refines.
