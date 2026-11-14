(** The rule-list scanner with explicit wrapping machine-index additions.
    The source branch/progress order is unchanged. Bounded arrays refine the
    natural indexed loop at the level of the full located result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorIndCtor ScanCursorIndCtorWord ScanCursorIndCtorList.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorIndCtorListWord.
Fixpoint loopFuel(width fuel:nat)(b:Bytes)(i:nat)(acc:list IndCtorRec)(wantItem:bool):Result(list IndCtorRec):=
 match fuel with
 |0=>Failure expectedList i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel width fuel b((i+1)mod width)acc wantItem
   else if c=?93 then
     if wantItem&&negb(length acc=?0)then Failure expectedList i else Success(rev acc)((i+1)mod width)
   else if c=?44 then
     if wantItem then Failure expectedList i else loopFuel width fuel b((i+1)mod width)acc true
   else if c=?123 then
     if negb wantItem then Failure expectedList i else
     match ScanCursorIndCtorWord.scanIndCtor width b i with
     |Failure tag position=>Failure tag position
     |Success value e=>if i<?e then loopFuel width fuel b e(value::acc)false else Failure noProgress i end
   else Failure expectedList i
   else Failure expectedList i
 end.
Definition scanIndCtorListLoop(width:nat)(b:Bytes)(i:nat)(acc:list IndCtorRec)(wantItem:bool):Result(list IndCtorRec):=
 loopFuel width(length b-i)b i acc wantItem.
Definition scanIndCtors(width:nat)(b:Bytes)(i:nat):Result(list IndCtorRec):=
 if ScanCursor.byteAt b i=?91 then scanIndCtorListLoop width b((i+1)mod width)[]true else Failure expectedList i.
Theorem loopFuel_refines:forall fuel width b i acc wantItem,length b<width->
 loopFuel width fuel b i acc wantItem=ScanCursorIndCtorList.loopFuel fuel b i acc wantItem.
Proof.
 induction fuel as[|fuel ih];intros width b i acc wantItem size;[reflexivity|].
 cbn[loopFuel ScanCursorIndCtorList.loopFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside.
 assert(step:((i+1)mod width)=S i)by(rewrite Nat.mod_small by lia;lia).
 rewrite step;destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?93);[destruct(wantItem&&negb(length acc=?0));reflexivity|].
 destruct(ScanCursor.byteAt b i=?44);[destruct wantItem;[reflexivity|apply ih;assumption]|].
 destruct(ScanCursor.byteAt b i=?123);[|reflexivity].
 destruct wantItem;cbn[negb];[|reflexivity].
 rewrite ScanCursorIndCtorWord.located_refines by assumption.
 destruct(ScanCursorIndCtor.scanIndCtor b i)as[value endpoint|tag position];[|reflexivity].
 destruct(i<?endpoint);[apply ih;assumption|reflexivity].
Qed.
Theorem located_refines:forall width b i,length b<width->
 scanIndCtors width b i=ScanCursorIndCtorList.scanIndCtors b i.
Proof.
 intros width b i size;unfold scanIndCtors,ScanCursorIndCtorList.scanIndCtors.
 destruct(ScanCursor.byteAt b i=?91)eqn:opening;[|reflexivity].
 apply Nat.eqb_eq in opening.
 assert(inside:i<length b).
 { destruct(Nat.lt_ge_cases i(length b))as[yes|no];[assumption|].
   unfold ScanCursor.byteAt in opening;rewrite nth_overflow in opening by assumption;discriminate. }
 assert(step:((i+1)mod width)=S i)by(rewrite Nat.mod_small by lia;lia).
 rewrite step;apply loopFuel_refines;assumption.
Qed.
Theorem list_refines:forall width b i,length b<width->
 erase b(scanIndCtors width b i)=Scan.naiveIndCtors(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorIndCtorList.refines. Qed.
Example empty:scanIndCtors 256[91;93]0=Success[]2.
Proof. vm_compute;reflexivity. Qed.
Example missing_fields:scanIndCtors 256[91;123;125;93]0=Failure missingKey 2.
Proof. vm_compute;reflexivity. Qed.
Example bad_item:scanIndCtors 256[91;49;93]0=Failure expectedList 1.
Proof. vm_compute;reflexivity. Qed.
End ScanCursorIndCtorListWord.
Print Assumptions ScanCursorIndCtorListWord.list_refines.
