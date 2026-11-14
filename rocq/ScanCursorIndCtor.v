(** Mechanically transcribed Fast.lean scanIndCtorLoop control and state
    updates. Each source branch is checked against the accepted extraction grammar. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBoolWord ScanCursorRuleList ScanCursorRuleListWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorIndCtor.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(isUns:bool)(lps:list nat)(nm:nat)(nF:nat)(nP:nat)(ty:nat)(ci:option nat)(ind:option nat):Result IndCtorRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)wantMember seen isUns lps nm nF nP ty ci ind
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 252=?252)then Failure missingKey i
     else Success(mkIndCtorRec(mkCVRec nm lps ty)isUns nF nP ci ind)(S i)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen isUns lps nm nF nP ty ci ind
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else
     match ScanFastKey.keyAt b i(ke-(i+1)) with
     |kCidx=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 1) isUns lps nm nF nP ty (Some (ScanCursorWord.readNatAt b v e)) ind else Failure noProgress i
     |kInduct=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 2) isUns lps nm nF nP ty ci (Some (ScanCursorWord.readNatAt b v e)) else Failure noProgress i
     |kIsUnsafe=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else
       match ScanCursorResult.scanBool b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 4) x lps nm nF nP ty ci ind else Failure noProgress i end
     |kLevelParams=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else
       match ScanCursorNatList.scanNatList b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 8) isUns x nm nF nP ty ci ind else Failure noProgress i end
     |kName=>if negb(Nat.land seen 16=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 16) isUns lps (ScanCursorWord.readNatAt b v e) nF nP ty ci ind else Failure noProgress i
     |kNumFields=>if negb(Nat.land seen 32=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 32) isUns lps nm (ScanCursorWord.readNatAt b v e) nP ty ci ind else Failure noProgress i
     |kNumParams=>if negb(Nat.land seen 64=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 64) isUns lps nm nF (ScanCursorWord.readNatAt b v e) ty ci ind else Failure noProgress i
     |kType=>if negb(Nat.land seen 128=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 128) isUns lps nm nF nP (ScanCursorWord.readNatAt b v e) ci ind else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanIndCtorLoop(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(isUns:bool)(lps:list nat)(nm:nat)(nF:nat)(nP:nat)(ty:nat)(ci:option nat)(ind:option nat):Result IndCtorRec:=
 loopFuel (length b-i)b i wantMember seen isUns lps nm nF nP ty ci ind.
Definition scanIndCtor(b:Bytes)(i:nat):Result IndCtorRec:=
 if ScanCursor.byteAt b i=?123 then scanIndCtorLoop b(S i)true 0 false [] 0 0 0 0 None None else Failure expectedObject i.
Definition fields(k:Key):option(ScanCursorObject.Slot IndCtorRec):=match k with
  | kCidx => Some (ScanCursorObject.slotOf 1 ScanCursorObjectReaders.natural (fun x r => Scan.set_ctorCidx (Some x) r))
  | kInduct => Some (ScanCursorObject.slotOf 2 ScanCursorObjectReaders.natural (fun x r => Scan.set_ctorInduct (Some x) r))
  | kIsUnsafe => Some (ScanCursorObject.slotOf 4 ScanCursorResult.scanBool Scan.set_ctorIsUnsafe)
  | kLevelParams => Some (ScanCursorObject.slotOf 8 ScanCursorNatList.scanNatList (fun x r => Scan.set_ctorCV (Scan.set_cvLevelParams x (ctorCV r)) r))
  | kName => Some (ScanCursorObject.slotOf 16 ScanCursorObjectReaders.natural (fun x r => Scan.set_ctorCV (Scan.set_cvName x (ctorCV r)) r))
  | kNumFields => Some (ScanCursorObject.slotOf 32 ScanCursorObjectReaders.natural Scan.set_ctorNumFields)
  | kNumParams => Some (ScanCursorObject.slotOf 64 ScanCursorObjectReaders.natural Scan.set_ctorNumParams)
  | kType => Some (ScanCursorObject.slotOf 128 ScanCursorObjectReaders.natural (fun x r => Scan.set_ctorCV (Scan.set_cvType x (ctorCV r)) r))
  | _ => None end.
Definition finish(value:IndCtorRec):IndCtorRec:=value.
Theorem fields_refine:ScanCursorObject.FieldsRefine fields Scan.indCtorFields.
Proof.
 intro key;destruct key;cbn[fields Scan.indCtorFields];try exact I.
 all: split;[reflexivity|intros;apply ScanCursorObject.slotOf_refines;
   first[apply ScanCursorObjectReaders.natural_refines|apply ScanCursorNatList.refines|apply ScanCursorResult.scanBool_refines|apply ScanCursorRuleList.refines]].
Qed.
Theorem loop_spec:forall fuel b i want seen isUns lps nm nF nP ty ci ind,
 loopFuel fuel b i want seen isUns lps nm nF nP ty ci ind=
 ScanCursorObject.mapResult finish(ScanCursorObject.loopFuel fields 252 fuel b i want seen(mkIndCtorRec(mkCVRec nm lps ty)isUns nF nP ci ind)).
Proof.
 induction fuel as[|fuel ih];intros b i want seen isUns lps nm nF nP ty ci ind;[reflexivity|].
 cbn[loopFuel ScanCursorObject.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 252=?252));reflexivity]|].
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
   | |-context[ScanCursorRuleList.scanRules ?b ?i]=>destruct(ScanCursorRuleList.scanRules b i)
   | |-context[ScanCursorResult.scanBool ?b ?i]=>destruct(ScanCursorResult.scanBool b i)
   end;cbn[ScanCursorObject.mapResult fst snd Scan.set_ctorCV Scan.set_ctorCidx Scan.set_ctorInduct Scan.set_ctorIsUnsafe Scan.set_ctorNumFields Scan.set_ctorNumParams Scan.set_cvLevelParams Scan.set_cvName Scan.set_cvType cvName cvLevelParams cvType ctorCV ctorIsUnsafe ctorNumFields ctorNumParams ctorCidx ctorInduct typeCV typeCtors typeIsRec typeIsReflexive typeIsUnsafe typeNumIndices typeNumNested typeNumParams recCV recIsUnsafe recK recNumIndices recNumMinors recNumMotives recNumParams recRules]);try reflexivity;apply ih.
Qed.
Theorem generic:forall b i,scanIndCtor b i=
 ScanCursorObject.mapResult finish(ScanCursorObject.scanObject fields 252(mkIndCtorRec(mkCVRec 0 [] 0)false 0 0 None None)b i).
Proof.
 intros b i;unfold scanIndCtor,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanIndCtor b i)=Scan.naiveIndCtor(skipn i b).
Proof.
 intros b i;rewrite generic;unfold Scan.naiveIndCtor.
 apply ScanCursorObject.finished_refines;apply fields_refine.
Qed.
End ScanCursorIndCtor.
Print Assumptions ScanCursorIndCtor.refines.
