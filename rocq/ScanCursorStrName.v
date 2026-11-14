(** Direct Fast.lean StrName loop, including validation of dropped fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanFastString ScanFastStringWord ScanCursorBinderInfo ScanCursorBoolWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorStrName.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(pre:nat)(s:Bytes):Result NameRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)wantMember seen pre s
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 3=?3)then Failure missingKey i
     else Success(NRStr pre s)(S i)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen pre s
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in
     let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else
     if v=?i then Failure expectedColon i else
     match ScanFastKey.keyAt b i(ke-(i+1)) with
     |kPre=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 1)(ScanCursorWord.readNatAt b v e) s else Failure noProgress i
     |kStr=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       match ScanFastString.scanString b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 2)pre x else Failure noProgress i end
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanStrNameLoop(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(pre:nat)(s:Bytes):Result NameRec:=
 loopFuel (length b-i)b i wantMember seen pre s.
Definition scanStrName(b:Bytes)(i:nat):Result NameRec:=
 if ScanCursor.byteAt b i=?123 then scanStrNameLoop b(S i)true 0 0 [] else Failure expectedObject i.
Definition fields(key:Key):option(ScanCursorObject.Slot(nat*Bytes)):=match key with
 |kPre=>Some(ScanCursorObject.slotOf 1 ScanCursorObjectReaders.natural(fun x st=>(x,snd st)))
 |kStr=>Some(ScanCursorObject.slotOf 2 ScanFastString.scanString(fun x st=>(fst st,x)))
 |_=>None end.
Definition finish(value:nat*Bytes):NameRec:=NRStr(fst value)(snd value).
Theorem fields_refine:ScanCursorObject.FieldsRefine fields Scan.strNameFields.
Proof.
 intro key;destruct key;cbn[fields Scan.strNameFields];try exact I.
 all: split;[reflexivity|intros;apply ScanCursorObject.slotOf_refines;
   first[apply ScanCursorObjectReaders.natural_refines|apply ScanFastString.refines|apply ScanCursorBinderInfo.refines|apply ScanCursorResult.scanBool_refines]].
Qed.
Theorem loop_spec:forall fuel b i want seen pre s,
 loopFuel fuel b i want seen pre s=
 ScanCursorObject.mapResult finish(ScanCursorObject.loopFuel fields 3 fuel b i want seen(pre,s)).
Proof.
 induction fuel as[|fuel ih];intros b i want seen pre s;[reflexivity|].
 cbn[loopFuel ScanCursorObject.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 3=?3));reflexivity]|].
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
   | |-context[ScanFastString.scanString ?b ?i]=>destruct(ScanFastString.scanString b i)
   | |-context[ScanCursorResult.scanBool ?b ?i]=>destruct(ScanCursorResult.scanBool b i)
   end;cbn[ScanCursorObject.mapResult fst snd]);try reflexivity;apply ih.
Qed.
Theorem generic:forall b i,scanStrName b i=
 ScanCursorObject.mapResult finish(ScanCursorObject.scanObject fields 3(0,[])b i).
Proof.
 intros b i;unfold scanStrName,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanStrName b i)=Scan.naiveStrName(skipn i b).
Proof.
 intros b i;rewrite generic;unfold Scan.naiveStrName.
 apply ScanCursorObject.finished_refines;apply fields_refine.
Qed.
End ScanCursorStrName.
Print Assumptions ScanCursorStrName.refines.
