(** Mechanically transcribed Fast.lean scanIndCtorLoop control and state
    updates. Each source branch is checked against the accepted extraction grammar. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBoolWord ScanCursorRuleList ScanCursorRuleListWord ScanCursorIndCtor.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorIndCtorWord.
Fixpoint loopFuel(width:nat)(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(isUns:bool)(lps:list nat)(nm:nat)(nF:nat)(nP:nat)(ty:nat)(ci:option nat)(ind:option nat):Result IndCtorRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel width fuel b((i+1)mod width)wantMember seen isUns lps nm nF nP ty ci ind
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 252=?252)then Failure missingKey i
     else Success(mkIndCtorRec(mkCVRec nm lps ty)isUns nF nP ci ind)((i+1)mod width)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel width fuel b((i+1)mod width)true seen isUns lps nm nF nP ty ci ind
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b((i+1)mod width)in let v:=ScanCursorValue.valueAtWord width b i ke in
     if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else
     match ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke((i+1)mod width)) with
     |kCidx=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 1)) isUns lps nm nF nP ty (Some (ScanCursorWord.readNatAt b v e)) ind else Failure noProgress i
     |kInduct=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 2)) isUns lps nm nF nP ty ci (Some (ScanCursorWord.readNatAt b v e)) else Failure noProgress i
     |kIsUnsafe=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else
       match ScanCursorBoolWord.scanBool width b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 4)) x lps nm nF nP ty ci ind else Failure noProgress i end
     |kLevelParams=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else
       match ScanCursorNatListWord.scanNatList width b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 8)) isUns x nm nF nP ty ci ind else Failure noProgress i end
     |kName=>if negb(Nat.land seen 16=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 16)) isUns lps (ScanCursorWord.readNatAt b v e) nF nP ty ci ind else Failure noProgress i
     |kNumFields=>if negb(Nat.land seen 32=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 32)) isUns lps nm (ScanCursorWord.readNatAt b v e) nP ty ci ind else Failure noProgress i
     |kNumParams=>if negb(Nat.land seen 64=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 64)) isUns lps nm nF (ScanCursorWord.readNatAt b v e) ty ci ind else Failure noProgress i
     |kType=>if negb(Nat.land seen 128=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 128)) isUns lps nm nF nP (ScanCursorWord.readNatAt b v e) ci ind else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanIndCtorLoop(width:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(isUns:bool)(lps:list nat)(nm:nat)(nF:nat)(nP:nat)(ty:nat)(ci:option nat)(ind:option nat):Result IndCtorRec:=
 loopFuel width (length b-i)b i wantMember seen isUns lps nm nF nP ty ci ind.
Definition scanIndCtor(width:nat)(b:Bytes)(i:nat):Result IndCtorRec:=
 if ScanCursor.byteAt b i=?123 then scanIndCtorLoop width b((i+1)mod width)true 0 false [] 0 0 0 0 None None else Failure expectedObject i.
Theorem loopFuel_refines:forall fuel width b i want seen isUns lps nm nF nP ty ci ind,length b<width->seen<Nat.pow 2 32->
 loopFuel width fuel b i want seen isUns lps nm nF nP ty ci ind=ScanCursorIndCtor.loopFuel fuel b i want seen isUns lps nm nF nP ty ci ind.
Proof.
 induction fuel as[|fuel ih];intros width b i want seen isUns lps nm nF nP ty ci ind size small;[reflexivity|].
 cbn[loopFuel ScanCursorIndCtor.loopFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside.
 assert(next:((i+1)mod width)=i+1)by(apply Nat.mod_small;lia).
 rewrite next,Nat.add_1_r.
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 252=?252));reflexivity]|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih;assumption]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(S i)=?0)eqn:key_failed;[reflexivity|].
 apply Nat.eqb_neq in key_failed;destruct(ScanCursorKey.keyEnd_bounds b(S i)key_failed)as[key_lo key_hi].
 rewrite ScanCursorValue.word_refines by assumption.
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(S i))=?i);[reflexivity|].
 rewrite ScanCursorNumNameWord.sub_exact by lia.
 rewrite ScanFastKeyWordProof.natural_refinement by lia.
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(S i)-S i));try reflexivity.
 all: try rewrite ScanCursorNatListWord.located_refines by assumption.
 all: try rewrite ScanCursorBoolWord.refines by assumption.
 all: try rewrite ScanCursorRuleListWord.located_refines by assumption.
 all: repeat (match goal with
   |-context[if ?test then _ else _]=>destruct test
   | |-context[ScanCursorNatList.scanNatList ?b ?i]=>destruct(ScanCursorNatList.scanNatList b i)
   | |-context[ScanCursorRuleList.scanRules ?b ?i]=>destruct(ScanCursorRuleList.scanRules b i)
   | |-context[ScanCursorResult.scanBool ?b ?i]=>destruct(ScanCursorResult.scanBool b i)
   end);try reflexivity.
 all: match goal with|-context[ScanCursorNumNameWord.u32(Nat.lor ?bits ?mask)]=>
   destruct(ScanCursorMask.u32_update bits mask small ltac:(apply ScanCursorMask.source_literal;lia))as[update bounded];
   rewrite update;apply ih;assumption end.
Qed.
Theorem located_refines:forall width b i,length b<width->
 scanIndCtor width b i=ScanCursorIndCtor.scanIndCtor b i.
Proof.
 intros width b i size;unfold scanIndCtor,ScanCursorIndCtor.scanIndCtor.
 destruct(ScanCursor.byteAt b i=?123)eqn:opening;[|reflexivity].
 apply Nat.eqb_eq in opening;pose proof(ScanCursorValue.byte_inside b i 123 ltac:(lia)opening)as inside.
 assert(next:((i+1)mod width)=S i)by(rewrite Nat.mod_small by lia;lia).
 rewrite next;apply loopFuel_refines;[assumption|apply ScanCursorMask.source_literal;lia].
Qed.
Theorem list_refines:forall width b i,length b<width->
 erase b(scanIndCtor width b i)=Scan.naiveIndCtor(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorIndCtor.refines. Qed.
End ScanCursorIndCtorWord.
Print Assumptions ScanCursorIndCtorWord.list_refines.
