(** The numeric-list scanner with explicit wrapping machine-index additions.
    The source branch/progress order is unchanged. Bounded arrays refine the
    natural indexed loop at the level of the full located result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorNatList.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorNatListWord.
Fixpoint loopFuel(width fuel:nat)(b:Bytes)(i:nat)(acc:list nat)(wantItem:bool):Result(list nat):=
 match fuel with
 |0=>Failure expectedList i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel width fuel b((i+1)mod width)acc wantItem
   else if c=?93 then
     if wantItem&&negb(length acc=?0)then Failure expectedList i else Success(rev acc)((i+1)mod width)
   else if c=?44 then
     if wantItem then Failure expectedList i else loopFuel width fuel b((i+1)mod width)acc true
   else if Scan.isDigit c then
     if negb wantItem then Failure expectedList i else
     let e:=ScanCursorNumber.numEnd b i in
     if e=?i then Failure expectedNat i
     else if i<?e then loopFuel width fuel b e(ScanCursorWord.readNatAt b i e::acc)false
     else Failure noProgress i
   else Failure expectedList i
   else Failure expectedList i
 end.
Definition scanNatListLoop(width:nat)(b:Bytes)(i:nat)(acc:list nat)(wantItem:bool):Result(list nat):=
 loopFuel width(length b-i)b i acc wantItem.
Definition scanNatList(width:nat)(b:Bytes)(i:nat):Result(list nat):=
 if ScanCursor.byteAt b i=?91 then scanNatListLoop width b((i+1)mod width)[]true else Failure expectedList i.
Theorem loopFuel_refines:forall fuel width b i acc wantItem,length b<width->
 loopFuel width fuel b i acc wantItem=ScanCursorNatList.loopFuel fuel b i acc wantItem.
Proof.
 induction fuel as[|fuel ih];intros width b i acc wantItem size;[reflexivity|].
 cbn[loopFuel ScanCursorNatList.loopFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside.
 assert(step:((i+1)mod width)=S i)by(rewrite Nat.mod_small by lia;lia).
 rewrite step;destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?93);[destruct(wantItem&&negb(length acc=?0));reflexivity|].
 destruct(ScanCursor.byteAt b i=?44);[destruct wantItem;[reflexivity|apply ih;assumption]|].
 destruct(Scan.isDigit(ScanCursor.byteAt b i));[|reflexivity].
 destruct wantItem;cbn[negb];[|reflexivity].
 destruct(ScanCursorNumber.numEnd b i=?i);[reflexivity|].
 destruct(i<?ScanCursorNumber.numEnd b i);[apply ih;assumption|reflexivity].
Qed.
Theorem located_refines:forall width b i,length b<width->
 scanNatList width b i=ScanCursorNatList.scanNatList b i.
Proof.
 intros width b i size;unfold scanNatList,ScanCursorNatList.scanNatList.
 destruct(ScanCursor.byteAt b i=?91)eqn:opening;[|reflexivity].
 apply Nat.eqb_eq in opening.
 assert(inside:i<length b).
 { destruct(Nat.lt_ge_cases i(length b))as[yes|no];[assumption|].
   unfold ScanCursor.byteAt in opening;rewrite nth_overflow in opening by assumption;discriminate. }
 assert(step:((i+1)mod width)=S i)by(rewrite Nat.mod_small by lia;lia).
 rewrite step;apply loopFuel_refines;assumption.
Qed.
Theorem list_refines:forall width b i,length b<width->
 erase b(scanNatList width b i)=Scan.naiveNatList(skipn i b).
Proof. intros;rewrite located_refines by assumption;apply ScanCursorNatList.refines. Qed.
Theorem success_bounds:forall width b i values next,length b<width->
 scanNatList width b i=Success values next->i<next/\next<width.
Proof.
 intros width b i values next size run;rewrite located_refines in run by assumption.
 unfold ScanCursorNatList.scanNatList in run.
 destruct(ScanCursor.byteAt b i=?91)eqn:opening;[|discriminate].
 apply Nat.eqb_eq in opening.
 assert(inside:i<length b).
 { destruct(Nat.lt_ge_cases i(length b))as[yes|no];[assumption|].
   unfold ScanCursor.byteAt in opening;rewrite nth_overflow in opening by assumption;discriminate. }
 pose proof(ScanCursorNatList.loopFuel_bounds(length b-S i)b(S i)[]true ltac:(lia))as bounds.
 change(ScanCursorNatList.loopFuel(length b-S i)b(S i)[]true=Success values next)in run.
 rewrite run in bounds;lia.
Qed.
Example trailing_comma:scanNatList 256[91;49;44;93]0=Failure expectedList 3.
Proof. vm_compute;reflexivity. Qed.
Example leading_zero_number:scanNatList 256[91;48;49;93]0=Failure expectedNat 1.
Proof. vm_compute;reflexivity. Qed.
Example missing_separator:scanNatList 256[91;49;32;50;93]0=Failure expectedList 3.
Proof. vm_compute;reflexivity. Qed.
End ScanCursorNatListWord.
Print Assumptions ScanCursorNatListWord.located_refines.
Print Assumptions ScanCursorNatListWord.list_refines.
Print Assumptions ScanCursorNatListWord.success_bounds.
