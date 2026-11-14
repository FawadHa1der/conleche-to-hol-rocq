(** Direct Fast.lean LetExpr loop, including validation of dropped fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBinderInfo ScanCursorBoolWord ScanCursorLetExpr.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorLetExprWord.
Fixpoint loopFuel(width:nat)(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(bd:nat)(ty:nat)(vl:nat):Result ExprRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel width fuel b((i+1)mod width)wantMember seen bd ty vl
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 27=?27)then Failure missingKey i
     else Success(ERLet ty vl bd)((i+1)mod width)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel width fuel b((i+1)mod width)true seen bd ty vl
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b((i+1)mod width)in
     let v:=ScanCursorValue.valueAtWord width b i ke in
     if ke=?0 then Failure expectedKey i else
     if v=?i then Failure expectedColon i else
     match ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke((i+1)mod width)) with
     |kBody=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 1))(ScanCursorWord.readNatAt b v e) ty vl else Failure noProgress i
     |kName=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 2))bd ty vl else Failure noProgress i
     |kNondep=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else
       match ScanCursorBoolWord.scanBool width b v with
       |Failure tag position=>Failure tag position
       |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 4))bd ty vl else Failure noProgress i end
     |kType=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 8))bd (ScanCursorWord.readNatAt b v e) vl else Failure noProgress i
     |kValue=>if negb(Nat.land seen 16=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 16))bd ty (ScanCursorWord.readNatAt b v e) else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanLetExprLoop(width:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(bd:nat)(ty:nat)(vl:nat):Result ExprRec:=
 loopFuel width (length b-i)b i wantMember seen bd ty vl.
Definition scanLetExpr(width:nat)(b:Bytes)(i:nat):Result ExprRec:=
 if ScanCursor.byteAt b i=?123 then scanLetExprLoop width b((i+1)mod width)true 0 0 0 0 else Failure expectedObject i.
Theorem loopFuel_refines:forall fuel width b i want seen bd ty vl,length b<width->seen<Nat.pow 2 32->
 loopFuel width fuel b i want seen bd ty vl=ScanCursorLetExpr.loopFuel fuel b i want seen bd ty vl.
Proof.
 induction fuel as[|fuel ih];intros width b i want seen bd ty vl size small;[reflexivity|].
 cbn[loopFuel ScanCursorLetExpr.loopFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside.
 assert(next:((i+1)mod width)=i+1)by(apply Nat.mod_small;lia).
 rewrite next,Nat.add_1_r.
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 27=?27));reflexivity]|].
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
 all: try rewrite ScanCursorBinderInfo.word_refines by assumption.
 all: try rewrite ScanCursorBoolWord.refines by assumption.
 all: repeat (match goal with
   |-context[if ?test then _ else _]=>destruct test
   | |-context[ScanCursorNatList.scanNatList ?b ?i]=>destruct(ScanCursorNatList.scanNatList b i)
   | |-context[ScanCursorResult.scanBool ?b ?i]=>destruct(ScanCursorResult.scanBool b i)
   end);try reflexivity.
 all: match goal with|-context[ScanCursorNumNameWord.u32(Nat.lor ?bits ?mask)]=>
   destruct(ScanCursorMask.u32_update bits mask small ltac:(apply ScanCursorMask.source_literal;lia))as[update bounded];
   rewrite update;apply ih;assumption end.
Qed.
Theorem located_refines:forall width b i,length b<width->
 scanLetExpr width b i=ScanCursorLetExpr.scanLetExpr b i.
Proof.
 intros width b i size;unfold scanLetExpr,ScanCursorLetExpr.scanLetExpr.
 destruct(ScanCursor.byteAt b i=?123)eqn:opening;[|reflexivity].
 apply Nat.eqb_eq in opening;pose proof(ScanCursorValue.byte_inside b i 123 ltac:(lia)opening)as inside.
 assert(next:((i+1)mod width)=S i)by(rewrite Nat.mod_small by lia;lia).
 rewrite next;apply loopFuel_refines;[assumption|apply ScanCursorMask.source_literal;lia].
Qed.
Theorem list_refines:forall width b i,length b<width->
 erase b(scanLetExpr width b i)=Scan.naiveLetExpr(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorLetExpr.refines. Qed.
End ScanCursorLetExprWord.
Print Assumptions ScanCursorLetExprWord.list_refines.
