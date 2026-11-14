(** Direct Fast.lean rule-list loop (lines1355–1391), with the actual
    rule-object reader and its progress test in source order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorIndType ScanCursorList.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorIndTypeList.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(acc:list IndTypeRec)(wantItem:bool):Result(list IndTypeRec):=
 match fuel with
 |0=>Failure expectedList i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)acc wantItem
   else if c=?93 then
     if wantItem&&negb(length acc=?0)then Failure expectedList i else Success(rev acc)(S i)
   else if c=?44 then
     if wantItem then Failure expectedList i else loopFuel fuel b(S i)acc true
   else if c=?123 then
     if negb wantItem then Failure expectedList i else
     match ScanCursorIndType.scanIndType b i with
     |Failure tag position=>Failure tag position
     |Success value e=>if i<?e then loopFuel fuel b e(value::acc)false else Failure noProgress i end
   else Failure expectedList i
   else Failure expectedList i
 end.
Definition scanIndTypeListLoop(b:Bytes)(i:nat)(acc:list IndTypeRec)(wantItem:bool):Result(list IndTypeRec):=
 loopFuel(length b-i)b i acc wantItem.
Definition scanIndTypes(b:Bytes)(i:nat):Result(list IndTypeRec):=
 if ScanCursor.byteAt b i=?91 then scanIndTypeListLoop b(S i)[]true else Failure expectedList i.
Theorem loop_spec:forall fuel b i acc want,
 loopFuel fuel b i acc want=ScanCursorList.loopFuel(Nat.eqb 123)ScanCursorIndType.scanIndType fuel b i acc want.
Proof.
 induction fuel as[|fuel ih];intros b i acc want;[reflexivity|].
 cbn[loopFuel ScanCursorList.loopFuel].
 rewrite(Nat.eqb_sym(ScanCursor.byteAt b i)123).
 destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?93);[destruct(want&&negb(length acc=?0));reflexivity|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih]|].
 destruct(123=?ScanCursor.byteAt b i);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorIndType.scanIndType b i)as[value endpoint|tag position];[|reflexivity].
 destruct(i<?endpoint);[apply ih|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanIndTypes b i)=Scan.naiveIndTypes(skipn i b).
Proof.
 intros b i;unfold scanIndTypes,scanIndTypeListLoop;rewrite loop_spec.
 change(erase b(ScanCursorList.scanList(Nat.eqb 123)ScanCursorIndType.scanIndType b i)=Scan.naiveIndTypes(skipn i b)).
 apply ScanCursorList.refines;apply ScanCursorIndType.refines.
Qed.
End ScanCursorIndTypeList.
Print Assumptions ScanCursorIndTypeList.refines.
