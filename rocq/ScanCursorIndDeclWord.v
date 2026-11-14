(** Direct Fast.lean IndDecl control and source state updates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorMask ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorBoolWord ScanFastString ScanFastStringWord
 ScanCursorIndCtorList ScanCursorIndCtorListWord ScanCursorIndTypeList ScanCursorIndTypeListWord ScanCursorIndRecList ScanCursorIndRecListWord ScanCursorIndDecl.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorIndDeclWord.
Fixpoint loopFuel(width:nat)(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(ctors:list IndCtorRec)(recs:list IndRecRec)(types:list IndTypeRec):Result DeclRec:=
 match fuel with |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then loopFuel width fuel b((i+1)mod width)wantMember seen ctors recs types
 else if c=?125 then if wantMember&&negb(seen=?0)then Failure expectedKey i
 else if negb(Nat.land seen 26=?26)then Failure missingKey i else Success(DRInd types ctors recs)((i+1)mod width)
 else if c=?44 then if wantMember then Failure expectedKey i else loopFuel width fuel b((i+1)mod width)true seen ctors recs types
 else if c=?34 then if negb wantMember then Failure expectedComma i else
 let ke:=ScanCursorKey.keyEnd b((i+1)mod width)in let v:=ScanCursorValue.valueAtWord width b i ke in
 if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else match ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke((i+1)mod width))with
|kAll=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else match ScanCursorNatListWord.scanNatList width b v with |Failure tag position=>Failure tag position |Success _x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 1)) ctors recs types else Failure noProgress i end|kCtors=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else match ScanCursorIndCtorListWord.scanIndCtors width b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 2)) x recs types else Failure noProgress i end|kIsUnsafe=>if negb(Nat.land seen 4=?0)then Failure duplicateKey i else match ScanCursorBoolWord.scanBool width b v with |Failure tag position=>Failure tag position |Success _x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 4)) ctors recs types else Failure noProgress i end|kRecs=>if negb(Nat.land seen 8=?0)then Failure duplicateKey i else match ScanCursorIndRecListWord.scanIndRecs width b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 8)) ctors x types else Failure noProgress i end|kTypes=>if negb(Nat.land seen 16=?0)then Failure duplicateKey i else match ScanCursorIndTypeListWord.scanIndTypes width b v with |Failure tag position=>Failure tag position |Success x e=>if i<?e then loopFuel width fuel b e false(ScanCursorNumNameWord.u32(Nat.lor seen 16)) ctors recs x else Failure noProgress i end|_=>Failure unknownKey i end else Failure expectedComma i else Failure expectedComma i end.
Definition scanIndDeclLoop(width:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen:nat)(ctors:list IndCtorRec)(recs:list IndRecRec)(types:list IndTypeRec):Result DeclRec:=
 loopFuel width (length b-i)b i wantMember seen ctors recs types.
Definition scanIndDecl(width:nat)(b:Bytes)(i:nat):Result DeclRec:=
 if ScanCursor.byteAt b i=?123 then scanIndDeclLoop width b((i+1)mod width)true 0 [] [] [] else Failure expectedObject i.
Theorem loopFuel_refines:forall fuel width b i want seen ctors recs types,length b<width->seen<Nat.pow 2 32->
 loopFuel width fuel b i want seen ctors recs types=ScanCursorIndDecl.loopFuel fuel b i want seen ctors recs types.
Proof.
 induction fuel as[|fuel ih];intros width b i want seen ctors recs types size small;[reflexivity|].
 cbn[loopFuel ScanCursorIndDecl.loopFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside.
 assert(next:((i+1)mod width)=i+1)by(apply Nat.mod_small;lia).
 rewrite next,Nat.add_1_r.
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 26=?26));reflexivity]|].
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
 all: try rewrite ScanFastStringWord.refines by assumption.
 all: try rewrite ScanCursorIndCtorListWord.located_refines by assumption.
 all: try rewrite ScanCursorIndTypeListWord.located_refines by assumption.
 all: try rewrite ScanCursorIndRecListWord.located_refines by assumption.
 all: repeat (match goal with
   |-context[if ?test then _ else _]=>destruct test
   | |-context[ScanCursorNatList.scanNatList ?b ?i]=>destruct(ScanCursorNatList.scanNatList b i)
   | |-context[ScanFastString.scanString ?b ?i]=>destruct(ScanFastString.scanString b i)
   | |-context[ScanCursorIndCtorList.scanIndCtors ?b ?i]=>destruct(ScanCursorIndCtorList.scanIndCtors b i)
   | |-context[ScanCursorIndTypeList.scanIndTypes ?b ?i]=>destruct(ScanCursorIndTypeList.scanIndTypes b i)
   | |-context[ScanCursorIndRecList.scanIndRecs ?b ?i]=>destruct(ScanCursorIndRecList.scanIndRecs b i)
   | |-context[ScanCursorResult.scanBool ?b ?i]=>destruct(ScanCursorResult.scanBool b i)
   end);try reflexivity.
 all: match goal with|-context[ScanCursorNumNameWord.u32(Nat.lor ?bits ?mask)]=>
   destruct(ScanCursorMask.u32_update bits mask small ltac:(apply ScanCursorMask.source_literal;lia))as[update bounded];
   rewrite update;apply ih;assumption end.
Qed.
Theorem located_refines:forall width b i,length b<width->
 scanIndDecl width b i=ScanCursorIndDecl.scanIndDecl b i.
Proof.
 intros width b i size;unfold scanIndDecl,ScanCursorIndDecl.scanIndDecl.
 destruct(ScanCursor.byteAt b i=?123)eqn:opening;[|reflexivity].
 apply Nat.eqb_eq in opening;pose proof(ScanCursorValue.byte_inside b i 123 ltac:(lia)opening)as inside.
 assert(next:((i+1)mod width)=S i)by(rewrite Nat.mod_small by lia;lia).
 rewrite next;apply loopFuel_refines;[assumption|apply ScanCursorMask.source_literal;lia].
Qed.
Theorem list_refines:forall width b i,length b<width->
 erase b(scanIndDecl width b i)=Scan.naiveIndDecl(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorIndDecl.refines. Qed.
End ScanCursorIndDeclWord.
Print Assumptions ScanCursorIndDeclWord.list_refines.
