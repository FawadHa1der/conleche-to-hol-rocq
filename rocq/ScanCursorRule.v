(** Direct Fast.lean three-field Rule object loop, checked through the reusable
    slot-control proof. The definition retains the actual source branches. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorObject ScanCursorObjectReaders.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorRule.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen ct nf rhs:nat):Result RuleRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)wantMember seen ct nf rhs
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 7=?7)then Failure missingKey i
     else Success(mkRuleRec ct nf rhs)(S i)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen ct nf rhs
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in
     let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else
     if v=?i then Failure expectedColon i else
     match ScanFastKey.keyAt b i(ke-(i+1))with
     |kCtor=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 1)(ScanCursorWord.readNatAt b v e) nf rhs
       else Failure noProgress i
     |kNfields=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 2)ct (ScanCursorWord.readNatAt b v e) rhs
       else Failure noProgress i
     |kRhs=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 4)ct nf (ScanCursorWord.readNatAt b v e)
       else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanRuleLoop(b:Bytes)(i:nat)(wantMember:bool)(seen ct nf rhs:nat):Result RuleRec:=
 loopFuel(length b-i)b i wantMember seen ct nf rhs.
Definition scanRule(b:Bytes)(i:nat):Result RuleRec:=
 if ScanCursor.byteAt b i=?123 then scanRuleLoop b(S i)true 0 0 0 0 else Failure expectedObject i.
Definition fields(key:Key):option(ScanCursorObject.Slot(RuleRec)):=match key with
 |kCtor=>Some(ScanCursorObject.slotOf 1 ScanCursorObjectReaders.natural(Scan.set_ruleCtor))
 |kNfields=>Some(ScanCursorObject.slotOf 2 ScanCursorObjectReaders.natural(Scan.set_ruleNfields))
 |kRhs=>Some(ScanCursorObject.slotOf 4 ScanCursorObjectReaders.natural(Scan.set_ruleRhs))
 |_=>None end.
Definition finish(value:RuleRec):RuleRec:=value.
Theorem fields_refine:ScanCursorObject.FieldsRefine fields Scan.ruleFields.
Proof.
 intro key;destruct key;cbn[fields Scan.ruleFields];try exact I.
 all: split;[reflexivity|intros;apply ScanCursorObject.slotOf_refines;apply ScanCursorObjectReaders.natural_refines].
Qed.
Theorem loop_spec:forall fuel b i want seen ct nf rhs,
 loopFuel fuel b i want seen ct nf rhs=
 ScanCursorObject.mapResult finish(ScanCursorObject.loopFuel fields 7 fuel b i want seen(mkRuleRec ct nf rhs)).
Proof.
 induction fuel as[|fuel ih];intros b i want seen ct nf rhs;[reflexivity|].
 cbn[loopFuel ScanCursorObject.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 7=?7));reflexivity]|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)));try reflexivity.
 all: cbn[fields ScanCursorObject.mask ScanCursorObject.read ScanCursorObject.slotOf ScanCursorObjectReaders.natural ScanCursorObject.mapResult].
 all: unfold ScanCursorObjectReaders.natural;cbn zeta.
 all: repeat match goal with|-context[if ?test then _ else _]=>
   destruct test;cbn[ScanCursorObject.mapResult fst snd Scan.set_ruleCtor Scan.set_ruleNfields Scan.set_ruleRhs ruleCtor ruleNfields ruleRhs]end;try reflexivity;apply ih.
Qed.
Theorem generic:forall b i,scanRule b i=
 ScanCursorObject.mapResult finish(ScanCursorObject.scanObject fields 7(mkRuleRec 0 0 0)b i).
Proof.
 intros b i;unfold scanRule,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanRule b i)=Scan.naiveRule(skipn i b).
Proof.
 intros b i;rewrite generic;unfold Scan.naiveRule.
 apply ScanCursorObject.finished_refines;apply fields_refine.
Qed.
End ScanCursorRule.
Print Assumptions ScanCursorRule.refines.
