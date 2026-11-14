(** Direct Fast.lean rule-list loop (lines1355–1391), with the actual
    rule-object reader and its progress test in source order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorRule ScanCursorList.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorRuleList.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(acc:list RuleRec)(wantItem:bool):Result(list RuleRec):=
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
     match ScanCursorRule.scanRule b i with
     |Failure tag position=>Failure tag position
     |Success value e=>if i<?e then loopFuel fuel b e(value::acc)false else Failure noProgress i end
   else Failure expectedList i
   else Failure expectedList i
 end.
Definition scanRuleListLoop(b:Bytes)(i:nat)(acc:list RuleRec)(wantItem:bool):Result(list RuleRec):=
 loopFuel(length b-i)b i acc wantItem.
Definition scanRules(b:Bytes)(i:nat):Result(list RuleRec):=
 if ScanCursor.byteAt b i=?91 then scanRuleListLoop b(S i)[]true else Failure expectedList i.
Theorem loop_spec:forall fuel b i acc want,
 loopFuel fuel b i acc want=ScanCursorList.loopFuel(Nat.eqb 123)ScanCursorRule.scanRule fuel b i acc want.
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
 destruct(ScanCursorRule.scanRule b i)as[value endpoint|tag position];[|reflexivity].
 destruct(i<?endpoint);[apply ih|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanRules b i)=Scan.naiveRules(skipn i b).
Proof.
 intros b i;unfold scanRules,scanRuleListLoop;rewrite loop_spec.
 change(erase b(ScanCursorList.scanList(Nat.eqb 123)ScanCursorRule.scanRule b i)=Scan.naiveRules(skipn i b)).
 apply ScanCursorList.refines;apply ScanCursorRule.refines.
Qed.
End ScanCursorRuleList.
Print Assumptions ScanCursorRuleList.refines.
