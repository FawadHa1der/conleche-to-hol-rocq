(** Direct numeric-name object loop over USize and UInt32 representatives.
    All cursor additions/subtractions and seen-mask updates are explicit;
    the reachable two-slot mask bound is derived from the initial state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumName.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorNumNameWord.
Definition sub(width x y:nat):nat:=(x+width-y)mod width.
Definition u32(n:nat):nat:=n mod(Nat.pow 2 32).
Lemma sub_exact:forall width x y,y<=x->x<width->sub width x y=x-y.
Proof.
 intros width x y lower upper;unfold sub.
 replace(x+width-y)with((x-y)+width)by lia.
 rewrite Nat.add_mod by lia;rewrite Nat.mod_same,Nat.add_0_r by lia.
 rewrite Nat.mod_mod by lia;apply Nat.mod_small;lia.
Qed.
Lemma u32_small:forall x,x<=3->u32 x=x.
Proof.
 intros x bound;unfold u32;apply Nat.mod_small.
 assert(power:4<=Nat.pow 2 32).
 { replace 4 with(Nat.pow 2 2)by reflexivity;apply Nat.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma seen_update:forall seen mask,seen<=3->(mask=1\/mask=2)->Nat.lor seen mask<=3.
Proof.
 intros seen mask bound [one|two];subst mask;
 do 4(destruct seen as[|seen];[vm_compute;lia|]);lia.
Qed.
Fixpoint loopFuel(width fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen n pre:nat):Result NameRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel width fuel b((i+1)mod width)wantMember seen n pre
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 3=?3)then Failure missingKey i
     else Success(NRNum pre n)((i+1)mod width)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel width fuel b((i+1)mod width)true seen n pre
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b((i+1)mod width)in
     let v:=ScanCursorValue.valueAtWord width b i ke in
     if ke=?0 then Failure expectedKey i else
     if v=?i then Failure expectedColon i else
     match ScanFastKeyWord.keyAt width b i(sub width ke((i+1)mod width))with
     |kI=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(u32(Nat.lor seen 1))(ScanCursorWord.readNatAt b v e)pre
       else Failure noProgress i
     |kPre=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(u32(Nat.lor seen 2))n(ScanCursorWord.readNatAt b v e)
       else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanNumNameLoop(width:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen n pre:nat):Result NameRec:=
 loopFuel width(length b-i)b i wantMember seen n pre.
Definition scanNumName(width:nat)(b:Bytes)(i:nat):Result NameRec:=
 if ScanCursor.byteAt b i=?123 then scanNumNameLoop width b((i+1)mod width)true 0 0 0 else Failure expectedObject i.
Theorem loopFuel_refines:forall fuel width b i want seen n pre,length b<width->seen<=3->
 loopFuel width fuel b i want seen n pre=ScanCursorNumName.loopFuel fuel b i want seen n pre.
Proof.
 induction fuel as[|fuel ih];intros width b i want seen n pre size small;[reflexivity|].
 cbn[loopFuel ScanCursorNumName.loopFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside.
 assert(next:((i+1)mod width)=i+1)by(apply Nat.mod_small;lia).
 rewrite next,Nat.add_1_r.
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 3=?3));reflexivity]|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih;assumption]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(S i)=?0)eqn:key_failed;[reflexivity|].
 apply Nat.eqb_neq in key_failed;destruct(ScanCursorKey.keyEnd_bounds b(S i)key_failed)as[key_lo key_hi].
 rewrite ScanCursorValue.word_refines by assumption.
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(S i))=?i);[reflexivity|].
 rewrite sub_exact by lia.
 rewrite ScanFastKeyWordProof.natural_refinement by lia.
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(S i)-S i));try reflexivity.
 all: match goal with|-context[if negb(Nat.land ?bits ?mask=?0)then _ else _]=>
   destruct(negb(Nat.land bits mask=?0))end;try reflexivity.
 all: match goal with|-context[if Nat.eqb(ScanCursorNumber.numEnd ?array ?start)?start then _ else _]=>
   destruct(Nat.eqb(ScanCursorNumber.numEnd array start)start)end;try reflexivity.
 all: match goal with|-context[if Nat.ltb ?from ?dest then _ else _]=>destruct(Nat.ltb from dest)end;try reflexivity.
 all: rewrite u32_small by(apply seen_update;auto).
 all: apply ih;[assumption|apply seen_update;auto].
Qed.
Theorem located_refines:forall width b i,length b<width->
 scanNumName width b i=ScanCursorNumName.scanNumName b i.
Proof.
 intros width b i size;unfold scanNumName,ScanCursorNumName.scanNumName.
 destruct(ScanCursor.byteAt b i=?123)eqn:opening;[|reflexivity].
 apply Nat.eqb_eq in opening;pose proof(ScanCursorValue.byte_inside b i 123 ltac:(lia)opening)as inside.
 assert(next:((i+1)mod width)=S i)by(rewrite Nat.mod_small by lia;lia).
 rewrite next;apply loopFuel_refines;[assumption|lia].
Qed.
Theorem list_refines:forall width b i,length b<width->
 erase b(scanNumName width b i)=Scan.naiveNumName(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorNumName.refines. Qed.
End ScanCursorNumNameWord.
Print Assumptions ScanCursorNumNameWord.loopFuel_refines.
Print Assumptions ScanCursorNumNameWord.list_refines.
