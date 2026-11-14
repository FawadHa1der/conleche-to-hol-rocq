(** Direct Fast.lean AxiomDecl control and source state updates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBoolWord ScanFastString ScanFastStringWord
 ScanCursorIndCtorList ScanCursorIndCtorListWord ScanCursorIndTypeList ScanCursorIndTypeListWord ScanCursorIndRecList ScanCursorIndRecListWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorAxiomDecl.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(isUns:bool)(lps:list nat)(nm:nat)(ty:nat):Result DeclRec:=
 match fuel with |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then loopFuel fuel b(S i)wantMember seen isUns lps nm ty
 else if c=?125 then if wantMember&&negb(seen=?0)then Failure expectedKey i
 else if negb(Nat.land seen 15=?15)then Failure missingKey i else Success(DRAx(mkCVRec nm lps ty)isUns)(S i)
 else if c=?44 then if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen isUns lps nm ty
 else if c=?34 then if negb wantMember then Failure expectedComma i else
 let ke:=ScanCursorKey.keyEnd b(i+1)in let v:=ScanCursorValue.valueAt b i ke in
 if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else match ScanFastKey.keyAt b i(ke-(i+1))with
|kIsUnsafe=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else match ScanCursorResult.scanBool b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 1) x lps nm ty else Failure noProgress i end|kLevelParams=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else match ScanCursorNatList.scanNatList b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 2) isUns x nm ty else Failure noProgress i end|kName=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else if i<?e then loopFuel fuel b e false(Nat.lor seen 4) isUns lps (ScanCursorWord.readNatAt b v e) ty else Failure noProgress i|kType=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else if i<?e then loopFuel fuel b e false(Nat.lor seen 8) isUns lps nm (ScanCursorWord.readNatAt b v e) else Failure noProgress i|_=>Failure unknownKey i end else Failure expectedComma i else Failure expectedComma i end.
Definition scanAxiomDeclLoop(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(isUns:bool)(lps:list nat)(nm:nat)(ty:nat):Result DeclRec:=
 loopFuel (length b-i)b i wantMember seen isUns lps nm ty.
Definition scanAxiomDecl(b:Bytes)(i:nat):Result DeclRec:=
 if ScanCursor.byteAt b i=?123 then scanAxiomDeclLoop b(S i)true 0 false [] 0 0 else Failure expectedObject i.
Definition fields(key:Key):option(ScanCursorObject.Slot(Scan.DeclFields)):=match key with
 |kIsUnsafe=>Some(ScanCursorObject.slotOf 1 ScanCursorResult.scanBool(Scan.set_declUnsafe))
 |kLevelParams=>Some(ScanCursorObject.slotOf 2 ScanCursorNatList.scanNatList(fun x r=>Scan.set_declCV(Scan.set_cvLevelParams x(Scan.declCV r))r))
 |kName=>Some(ScanCursorObject.slotOf 4 ScanCursorObjectReaders.natural(fun x r=>Scan.set_declCV(Scan.set_cvName x(Scan.declCV r))r))
 |kType=>Some(ScanCursorObject.slotOf 8 ScanCursorObjectReaders.natural(fun x r=>Scan.set_declCV(Scan.set_cvType x(Scan.declCV r))r))
 |_=>None end.
Definition finish(value:Scan.DeclFields):DeclRec:=DRAx(Scan.declCV value)(Scan.declUnsafe value).
Theorem fields_refine:ScanCursorObject.FieldsRefine fields Scan.axiomFields.
Proof.
 intro key;destruct key;cbn[fields Scan.axiomFields Scan.cvSlots];try exact I.
 all: split;[reflexivity|intros;apply ScanCursorObject.slotOf_refines;
   first[apply ScanCursorObjectReaders.natural_refines|apply ScanCursorNatList.refines|apply ScanCursorResult.scanBool_refines|apply ScanFastString.refines|apply ScanCursorIndCtorList.refines|apply ScanCursorIndTypeList.refines|apply ScanCursorIndRecList.refines]].
Qed.
Theorem loop_spec:forall fuel b i want seen isUns lps nm ty,
 loopFuel fuel b i want seen isUns lps nm ty=
 ScanCursorObject.mapResult finish(ScanCursorObject.loopFuel fields 15 fuel b i want seen(Scan.mkDeclFields(mkCVRec nm lps ty)isUns 0(HRRegular 0)[][])).
Proof.
 induction fuel as[|fuel ih];intros b i want seen isUns lps nm ty;[reflexivity|].
 cbn[loopFuel ScanCursorObject.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 15=?15));reflexivity]|].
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
   end;cbn[ScanCursorObject.mapResult fst snd Scan.set_cvLevelParams Scan.set_cvName Scan.set_cvType Scan.set_declCV Scan.set_declUnsafe Scan.declCV Scan.declUnsafe Scan.declValue Scan.declHints Scan.declSafety Scan.declKind cvName cvLevelParams cvType]);try reflexivity;apply ih.
Qed.
Theorem generic:forall b i,scanAxiomDecl b i=
 ScanCursorObject.mapResult finish(ScanCursorObject.scanObject fields 15(Scan.initialDecl)b i).
Proof.
 intros b i;unfold scanAxiomDecl,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanAxiomDecl b i)=Scan.naiveAxiomDecl(skipn i b).
Proof.
 intros b i;rewrite generic;unfold Scan.naiveAxiomDecl.
 apply ScanCursorObject.finished_refines;apply fields_refine.
Qed.
End ScanCursorAxiomDecl.
Print Assumptions ScanCursorAxiomDecl.refines.
