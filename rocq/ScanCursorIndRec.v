(** Mechanically transcribed Fast.lean scanIndRecLoop control and state
    updates. Each source branch is checked against the accepted extraction grammar. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBoolWord ScanCursorRuleList ScanCursorRuleListWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorIndRec.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(isUns:bool)(kf:bool)(lps:list nat)(nm:nat)(nIdx:nat)(nMin:nat)(nMot:nat)(nP:nat)(rules:list RuleRec)(ty:nat):Result IndRecRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)wantMember seen isUns kf lps nm nIdx nMin nMot nP rules ty
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 2046=?2046)then Failure missingKey i
     else Success(mkIndRecRec(mkCVRec nm lps ty)isUns kf nIdx nMin nMot nP rules)(S i)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen isUns kf lps nm nIdx nMin nMot nP rules ty
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else
     match ScanFastKey.keyAt b i(ke-(i+1)) with
     |kAll=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       match ScanCursorNatList.scanNatList b v with
       |Failure tag position=>Failure tag position
       |Success _x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 1) isUns kf lps nm nIdx nMin nMot nP rules ty else Failure noProgress i end
     |kIsUnsafe=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       match ScanCursorResult.scanBool b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 2) x kf lps nm nIdx nMin nMot nP rules ty else Failure noProgress i end
     |kK=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else
       match ScanCursorResult.scanBool b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 4) isUns x lps nm nIdx nMin nMot nP rules ty else Failure noProgress i end
     |kLevelParams=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else
       match ScanCursorNatList.scanNatList b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 8) isUns kf x nm nIdx nMin nMot nP rules ty else Failure noProgress i end
     |kName=>if negb(Nat.land seen 16=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 16) isUns kf lps (ScanCursorWord.readNatAt b v e) nIdx nMin nMot nP rules ty else Failure noProgress i
     |kNumIndices=>if negb(Nat.land seen 32=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 32) isUns kf lps nm (ScanCursorWord.readNatAt b v e) nMin nMot nP rules ty else Failure noProgress i
     |kNumMinors=>if negb(Nat.land seen 64=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 64) isUns kf lps nm nIdx (ScanCursorWord.readNatAt b v e) nMot nP rules ty else Failure noProgress i
     |kNumMotives=>if negb(Nat.land seen 128=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 128) isUns kf lps nm nIdx nMin (ScanCursorWord.readNatAt b v e) nP rules ty else Failure noProgress i
     |kNumParams=>if negb(Nat.land seen 256=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 256) isUns kf lps nm nIdx nMin nMot (ScanCursorWord.readNatAt b v e) rules ty else Failure noProgress i
     |kRules=>if negb(Nat.land seen 512=?0)then Failure duplicateKey i else
       match ScanCursorRuleList.scanRules b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel fuel b e false(Nat.lor seen 512) isUns kf lps nm nIdx nMin nMot nP x ty else Failure noProgress i end
     |kType=>if negb(Nat.land seen 1024=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 1024) isUns kf lps nm nIdx nMin nMot nP rules (ScanCursorWord.readNatAt b v e) else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanIndRecLoop(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(isUns:bool)(kf:bool)(lps:list nat)(nm:nat)(nIdx:nat)(nMin:nat)(nMot:nat)(nP:nat)(rules:list RuleRec)(ty:nat):Result IndRecRec:=
 loopFuel (length b-i)b i wantMember seen isUns kf lps nm nIdx nMin nMot nP rules ty.
Definition scanIndRec(b:Bytes)(i:nat):Result IndRecRec:=
 if ScanCursor.byteAt b i=?123 then scanIndRecLoop b(S i)true 0 false false [] 0 0 0 0 0 [] 0 else Failure expectedObject i.
Definition fields(k:Key):option(ScanCursorObject.Slot IndRecRec):=match k with
  | kAll => Some (ScanCursorObjectReaders.slotDrop 1 ScanCursorNatList.scanNatList)
  | kIsUnsafe => Some (ScanCursorObject.slotOf 2 ScanCursorResult.scanBool Scan.set_recIsUnsafe)
  | kK => Some (ScanCursorObject.slotOf 4 ScanCursorResult.scanBool Scan.set_recK)
  | kLevelParams => Some (ScanCursorObject.slotOf 8 ScanCursorNatList.scanNatList (fun x r => Scan.set_recCV (Scan.set_cvLevelParams x (recCV r)) r))
  | kName => Some (ScanCursorObject.slotOf 16 ScanCursorObjectReaders.natural (fun x r => Scan.set_recCV (Scan.set_cvName x (recCV r)) r))
  | kNumIndices => Some (ScanCursorObject.slotOf 32 ScanCursorObjectReaders.natural Scan.set_recNumIndices)
  | kNumMinors => Some (ScanCursorObject.slotOf 64 ScanCursorObjectReaders.natural Scan.set_recNumMinors)
  | kNumMotives => Some (ScanCursorObject.slotOf 128 ScanCursorObjectReaders.natural Scan.set_recNumMotives)
  | kNumParams => Some (ScanCursorObject.slotOf 256 ScanCursorObjectReaders.natural Scan.set_recNumParams)
  | kRules => Some (ScanCursorObject.slotOf 512 ScanCursorRuleList.scanRules Scan.set_recRules)
  | kType => Some (ScanCursorObject.slotOf 1024 ScanCursorObjectReaders.natural (fun x r => Scan.set_recCV (Scan.set_cvType x (recCV r)) r))
  | _ => None end.
Definition finish(value:IndRecRec):IndRecRec:=value.
Theorem fields_refine:ScanCursorObject.FieldsRefine fields Scan.indRecFields.
Proof.
 intro key;destruct key;cbn[fields Scan.indRecFields];try exact I.
 all: split;[reflexivity|intros;apply ScanCursorObject.slotOf_refines;
   first[apply ScanCursorObjectReaders.natural_refines|apply ScanCursorNatList.refines|apply ScanCursorResult.scanBool_refines|apply ScanCursorRuleList.refines]].
Qed.
Theorem loop_spec:forall fuel b i want seen isUns kf lps nm nIdx nMin nMot nP rules ty,
 loopFuel fuel b i want seen isUns kf lps nm nIdx nMin nMot nP rules ty=
 ScanCursorObject.mapResult finish(ScanCursorObject.loopFuel fields 2046 fuel b i want seen(mkIndRecRec(mkCVRec nm lps ty)isUns kf nIdx nMin nMot nP rules)).
Proof.
 induction fuel as[|fuel ih];intros b i want seen isUns kf lps nm nIdx nMin nMot nP rules ty;[reflexivity|].
 cbn[loopFuel ScanCursorObject.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 2046=?2046));reflexivity]|].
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
   end;cbn[ScanCursorObject.mapResult fst snd Scan.set_cvLevelParams Scan.set_cvName Scan.set_cvType Scan.set_recCV Scan.set_recIsUnsafe Scan.set_recK Scan.set_recNumIndices Scan.set_recNumMinors Scan.set_recNumMotives Scan.set_recNumParams Scan.set_recRules cvName cvLevelParams cvType ctorCV ctorIsUnsafe ctorNumFields ctorNumParams ctorCidx ctorInduct typeCV typeCtors typeIsRec typeIsReflexive typeIsUnsafe typeNumIndices typeNumNested typeNumParams recCV recIsUnsafe recK recNumIndices recNumMinors recNumMotives recNumParams recRules]);try reflexivity;apply ih.
Qed.
Theorem generic:forall b i,scanIndRec b i=
 ScanCursorObject.mapResult finish(ScanCursorObject.scanObject fields 2046(mkIndRecRec(mkCVRec 0 [] 0)false false 0 0 0 0 [])b i).
Proof.
 intros b i;unfold scanIndRec,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanIndRec b i)=Scan.naiveIndRec(skipn i b).
Proof.
 intros b i;rewrite generic;unfold Scan.naiveIndRec.
 apply ScanCursorObject.finished_refines;apply fields_refine.
Qed.
End ScanCursorIndRec.
Print Assumptions ScanCursorIndRec.refines.
