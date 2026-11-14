(** Direct Fast.lean DefDecl control and source state updates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBoolWord ScanFastString ScanFastStringWord ScanCursorHints ScanCursorHintsWord
 ScanCursorDefDecl.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
From ConLeche Require Import ScanCursorDefDeclWord ScanFastLibraryString.
Module ScanFastLibraryDefDecl.
Fixpoint loopFuel(width:nat)(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(hints:HintsRec)(lps:list nat)(nm:nat)(safety:Bytes)(ty:nat)(vl:nat):Result DeclRec:=
 match fuel with |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then loopFuel width fuel b((i+1)mod width)wantMember seen hints lps nm safety ty vl
 else if c=?125 then if wantMember&&negb(seen=?0)then Failure expectedKey i
 else if negb(Nat.land seen 124=?124)then Failure missingKey i else Success(DRDef(mkCVRec nm lps ty)vl hints safety)((i+1)mod width)
 else if c=?44 then if wantMember then Failure expectedKey i else loopFuel width fuel b((i+1)mod width)true seen hints lps nm safety ty vl
 else if c=?34 then if negb wantMember then Failure expectedComma i else
 let ke:=ScanCursorKey.keyEnd b((i+1)mod width)in let v:=ScanCursorValue.valueAtWord width b i ke in
 if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else match ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke((i+1)mod width))with
|kAll=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else match ScanCursorNatListWord.scanNatList width b v with |Failure tag position=>Failure tag position |Success _x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 1)) hints lps nm safety ty vl else Failure noProgress i end
 |kHints=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else match ScanCursorHintsWord.scanHints width b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 2)) x lps nm safety ty vl else Failure noProgress i end
 |kLevelParams=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else match ScanCursorNatListWord.scanNatList width b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 4)) hints x nm safety ty vl else Failure noProgress i end
 |kName=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 8)) hints lps (ScanCursorWord.readNatAt b v e) safety ty vl else Failure noProgress i
 |kSafety=>if negb(Nat.land seen 16=?0)then Failure duplicateKey i else match ScanFastLibraryString.scanString width b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 16)) hints lps nm x ty vl else Failure noProgress i end
 |kType=>if negb(Nat.land seen 32=?0)then Failure duplicateKey i else let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 32)) hints lps nm safety (ScanCursorWord.readNatAt b v e) vl else Failure noProgress i
 |kValue=>if negb(Nat.land seen 64=?0)then Failure duplicateKey i else let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 64)) hints lps nm safety ty (ScanCursorWord.readNatAt b v e) else Failure noProgress i
 |_=>Failure unknownKey i end else Failure expectedComma i else Failure expectedComma i end.
Definition scanDefDeclLoop(width:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(hints:HintsRec)(lps:list nat)(nm:nat)(safety:Bytes)(ty:nat)(vl:nat):Result DeclRec:=
 loopFuel width (length b-i)b i wantMember seen hints lps nm safety ty vl.
Definition scanDefDecl(width:nat)(b:Bytes)(i:nat):Result DeclRec:=
 if ScanCursor.byteAt b i=?123 then scanDefDeclLoop width b((i+1)mod width)true 0 (HRRegular 0) [] 0 [] 0 0 else Failure expectedObject i.
Theorem loopFuel_refines:forall fuel width b i want seen hints lps nm safety ty vl,length b<width->Forall(fun c=>c<256)b->
 loopFuel width fuel b i want seen hints lps nm safety ty vl=ScanCursorDefDeclWord.loopFuel width fuel b i want seen hints lps nm safety ty vl.
Proof.
 induction fuel as[|fuel ih];intros width b i want seen hints lps nm safety ty vl size bytes;[reflexivity|].
 cbn[loopFuel ScanCursorDefDeclWord.loopFuel].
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
 | |-context[ScanCursorNatListWord.scanNatList ?w ?b ?i]=>destruct(ScanCursorNatListWord.scanNatList w b i)
 | |-context[ScanCursorHintsWord.scanHints ?w ?b ?i]=>destruct(ScanCursorHintsWord.scanHints w b i)
 end;cbn beta iota zeta);try reflexivity;apply ih;assumption.
Qed.
Theorem located_refines:forall width b i,length b<width->Forall(fun c=>c<256)b->
 scanDefDecl width b i=ScanCursorDefDeclWord.scanDefDecl width b i.
Proof.
 intros width b i size bytes;unfold scanDefDecl,ScanCursorDefDeclWord.scanDefDecl.
 destruct(ScanCursor.byteAt b i=?123);[apply loopFuel_refines;assumption|reflexivity].
Qed.
Theorem list_refines:forall width b i,length b<width->Forall(fun c=>c<256)b->
 erase b(scanDefDecl width b i)=Scan.naiveDefDecl(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorDefDeclWord.list_refines;assumption. Qed.
End ScanFastLibraryDefDecl.
Print Assumptions ScanFastLibraryDefDecl.list_refines.
