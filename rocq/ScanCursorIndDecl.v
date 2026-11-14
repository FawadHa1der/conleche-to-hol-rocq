(** Direct Fast.lean IndDecl control and source state updates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBoolWord ScanFastString ScanFastStringWord
 ScanCursorIndCtorList ScanCursorIndCtorListWord ScanCursorIndTypeList ScanCursorIndTypeListWord ScanCursorIndRecList ScanCursorIndRecListWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorIndDecl.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(ctors:list IndCtorRec)(recs:list IndRecRec)(types:list IndTypeRec):Result DeclRec:=
 match fuel with |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then loopFuel fuel b(S i)wantMember seen ctors recs types
 else if c=?125 then if wantMember&&negb(seen=?0)then Failure expectedKey i
 else if negb(Nat.land seen 26=?26)then Failure missingKey i else Success(DRInd types ctors recs)(S i)
 else if c=?44 then if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen ctors recs types
 else if c=?34 then if negb wantMember then Failure expectedComma i else
 let ke:=ScanCursorKey.keyEnd b(i+1)in let v:=ScanCursorValue.valueAt b i ke in
 if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else match ScanFastKey.keyAt b i(ke-(i+1))with
|kAll=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else match ScanCursorNatList.scanNatList b v with |Failure tag position=>Failure tag position |Success _x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 1) ctors recs types else Failure noProgress i end|kCtors=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else match ScanCursorIndCtorList.scanIndCtors b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 2) x recs types else Failure noProgress i end|kIsUnsafe=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else match ScanCursorResult.scanBool b v with |Failure tag position=>Failure tag position |Success _x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 4) ctors recs types else Failure noProgress i end|kRecs=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else match ScanCursorIndRecList.scanIndRecs b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 8) ctors x types else Failure noProgress i end|kTypes=>if negb(Nat.land seen 16=?0)then Failure duplicateKey i else match ScanCursorIndTypeList.scanIndTypes b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 16) ctors recs x else Failure noProgress i end|_=>Failure unknownKey i end else Failure expectedComma i else Failure expectedComma i end.
Definition scanIndDeclLoop(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(ctors:list IndCtorRec)(recs:list IndRecRec)(types:list IndTypeRec):Result DeclRec:=
 loopFuel (length b-i)b i wantMember seen ctors recs types.
Definition scanIndDecl(b:Bytes)(i:nat):Result DeclRec:=
 if ScanCursor.byteAt b i=?123 then scanIndDeclLoop b(S i)true 0 [] [] [] else Failure expectedObject i.
Definition fields(key:Key):option(ScanCursorObject.Slot(list IndCtorRec*list IndRecRec*list IndTypeRec)):=match key with
 |kAll=>Some(ScanCursorObjectReaders.slotDrop 1 ScanCursorNatList.scanNatList)
 |kCtors=>Some(ScanCursorObject.slotOf 2 ScanCursorIndCtorList.scanIndCtors(fun x st=>let '(_,rs,ts):=st in(x,rs,ts)))
 |kIsUnsafe=>Some(ScanCursorObjectReaders.slotDrop 4 ScanCursorResult.scanBool)
 |kRecs=>Some(ScanCursorObject.slotOf 8 ScanCursorIndRecList.scanIndRecs(fun x st=>let '(cs,_,ts):=st in(cs,x,ts)))
 |kTypes=>Some(ScanCursorObject.slotOf 16 ScanCursorIndTypeList.scanIndTypes(fun x st=>let '(cs,rs,_):=st in(cs,rs,x)))
 |_=>None end.
Definition finish(value:list IndCtorRec*list IndRecRec*list IndTypeRec):DeclRec:=let '(ctors,recs,types):=value in DRInd types ctors recs.
Theorem fields_refine:ScanCursorObject.FieldsRefine fields Scan.indFields.
Proof.
 intro key;destruct key;cbn[fields Scan.indFields Scan.cvSlots];try exact I.
 all: split;[reflexivity|intros;apply ScanCursorObject.slotOf_refines;
   first[apply ScanCursorObjectReaders.natural_refines|apply ScanCursorNatList.refines|apply ScanCursorResult.scanBool_refines|apply ScanFastString.refines|apply ScanCursorIndCtorList.refines|apply ScanCursorIndTypeList.refines|apply ScanCursorIndRecList.refines]].
Qed.
Theorem loop_spec:forall fuel b i want seen ctors recs types,
 loopFuel fuel b i want seen ctors recs types=
 ScanCursorObject.mapResult finish(ScanCursorObject.loopFuel fields 26 fuel b i want seen((ctors,recs,types))).
Proof.
 induction fuel as[|fuel ih];intros b i want seen ctors recs types;[reflexivity|].
 cbn[loopFuel ScanCursorObject.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 26=?26));reflexivity]|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)));try reflexivity.
 all: cbn[fields ScanCursorObject.mask ScanCursorObject.read ScanCursorObject.slotOf ScanCursorObjectReaders.slotDrop ScanCursorObject.mapResult].
 all: try unfold ScanCursorObjectReaders.natural.
 all: cbn zeta.
 all: repeat (match goal with
   |-context[if ?test then _ else _]=>destruct test
   | |-context[ScanCursorNatList.scanNatList ?b ?i]=>destruct(ScanCursorNatList.scanNatList b i)
   | |-context[ScanFastString.scanString ?b ?i]=>destruct(ScanFastString.scanString b i)
   | |-context[ScanCursorIndCtorList.scanIndCtors ?b ?i]=>destruct(ScanCursorIndCtorList.scanIndCtors b i)
   | |-context[ScanCursorIndTypeList.scanIndTypes ?b ?i]=>destruct(ScanCursorIndTypeList.scanIndTypes b i)
   | |-context[ScanCursorIndRecList.scanIndRecs ?b ?i]=>destruct(ScanCursorIndRecList.scanIndRecs b i)
   | |-context[ScanCursorResult.scanBool ?b ?i]=>destruct(ScanCursorResult.scanBool b i)
   end;cbn[ScanCursorObject.mapResult fst snd  Scan.declCV Scan.declUnsafe Scan.declValue Scan.declHints Scan.declSafety Scan.declKind cvName cvLevelParams cvType]);try reflexivity;apply ih.
Qed.
Theorem generic:forall b i,scanIndDecl b i=
 ScanCursorObject.mapResult finish(ScanCursorObject.scanObject fields 26([],[],[])b i).
Proof.
 intros b i;unfold scanIndDecl,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanIndDecl b i)=Scan.naiveIndDecl(skipn i b).
Proof.
 intros b i;rewrite generic;unfold Scan.naiveIndDecl.
 apply ScanCursorObject.finished_refines;apply fields_refine.
Qed.
End ScanCursorIndDecl.
Print Assumptions ScanCursorIndDecl.refines.
