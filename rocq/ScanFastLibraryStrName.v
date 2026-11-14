(** Direct Fast.lean StrName loop, including validation of dropped fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanFastString ScanFastStringWord ScanCursorBinderInfo ScanCursorBoolWord ScanCursorStrName.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
From ConLeche Require Import ScanCursorStrNameWord ScanFastLibraryString.
Module ScanFastLibraryStrName.
Fixpoint loopFuel(width:nat)(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(pre:nat)(s:Bytes):Result NameRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel width fuel b((i+1)mod width)wantMember seen pre s
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 3=?3)then Failure missingKey i
     else Success(NRStr pre s)((i+1)mod width)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel width fuel b((i+1)mod width)true seen pre s
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b((i+1)mod width)in
     let v:=ScanCursorValue.valueAtWord width b i ke in
     if ke=?0 then Failure expectedKey i else
     if v=?i then Failure expectedColon i else
     match ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke((i+1)mod width)) with
     |kPre=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 1))(ScanCursorWord.readNatAt b v e) s else Failure noProgress i
     |kStr=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       match ScanFastLibraryString.scanString width b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 2))pre x else Failure noProgress i end
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanStrNameLoop(width:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(pre:nat)(s:Bytes):Result NameRec:=
 loopFuel width (length b-i)b i wantMember seen pre s.
Definition scanStrName(width:nat)(b:Bytes)(i:nat):Result NameRec:=
 if ScanCursor.byteAt b i=?123 then scanStrNameLoop width b((i+1)mod width)true 0 0 [] else Failure expectedObject i.
Theorem loopFuel_refines:forall fuel width b i want seen pre s,length b<width->Forall(fun c=>c<256)b->
 loopFuel width fuel b i want seen pre s=ScanCursorStrNameWord.loopFuel width fuel b i want seen pre s.
Proof.
 induction fuel as[|fuel ih];intros width b i want seen pre s size bytes;[reflexivity|].
 cbn[loopFuel ScanCursorStrNameWord.loopFuel].
 destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?125);[reflexivity|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih;assumption]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b((i+1)mod width)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAtWord width b i(ScanCursorKey.keyEnd b((i+1)mod width))=?i);[reflexivity|].
 destruct(ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width(ScanCursorKey.keyEnd b((i+1)mod width))((i+1)mod width)));try reflexivity.

 all: repeat rewrite ScanFastLibraryString.refines by assumption.
 all: repeat (match goal with
 | |-context[if ?test then _ else _]=>destruct test
 | |-context[match ScanFastKeyWord.keyAt ?w ?b ?i ?k with _=>_ end]=>destruct(ScanFastKeyWord.keyAt w b i k)
 | |-context[ScanFastStringWord.scanString ?w ?b ?i]=>destruct(ScanFastStringWord.scanString w b i)
 end;cbn beta iota zeta);try reflexivity;apply ih;assumption.
Qed.
Theorem located_refines:forall width b i,length b<width->Forall(fun c=>c<256)b->
 scanStrName width b i=ScanCursorStrNameWord.scanStrName width b i.
Proof.
 intros width b i size bytes;unfold scanStrName,ScanCursorStrNameWord.scanStrName.
 destruct(ScanCursor.byteAt b i=?123);[apply loopFuel_refines;assumption|reflexivity].
Qed.
Theorem list_refines:forall width b i,length b<width->Forall(fun c=>c<256)b->
 erase b(scanStrName width b i)=Scan.naiveStrName(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorStrNameWord.list_refines;assumption. Qed.
End ScanFastLibraryStrName.
Print Assumptions ScanFastLibraryStrName.list_refines.
