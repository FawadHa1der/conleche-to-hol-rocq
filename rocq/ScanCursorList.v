(** Reusable indexed list control, preserving the actual progress check.
    Concrete callers discharge the item-reader correspondence. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorQuotedNat.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorList.
Section Item.
Context {A:Type}(start:nat->bool)(reader:Bytes->nat->Result A).
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(acc:list A)(wantItem:bool):Result(list A):=
 match fuel with
 |0=>Failure expectedList i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)acc wantItem
   else if c=?93 then
     if wantItem&&negb(length acc=?0)then Failure expectedList i else Success(rev acc)(S i)
   else if c=?44 then
     if wantItem then Failure expectedList i else loopFuel fuel b(S i)acc true
   else if start c then
     if negb wantItem then Failure expectedList i else
     match reader b i with
     |Failure tag position=>Failure tag position
     |Success value e=>if i<?e then loopFuel fuel b e(value::acc)false else Failure noProgress i end
   else Failure expectedList i
   else Failure expectedList i
 end.
Definition scanListLoop(b:Bytes)(i:nat)(acc:list A)(wantItem:bool):Result(list A):=
 loopFuel(length b-i)b i acc wantItem.
Definition scanList(b:Bytes)(i:nat):Result(list A):=
 if ScanCursor.byteAt b i=?91 then scanListLoop b(S i)[]true else Failure expectedList i.
Variable old:Bytes->NRes A.
Hypothesis agreement:forall b i,erase b(reader b i)=old(skipn i b).
Theorem loopFuel_eval:forall fuel b i acc wantItem,length b-i<=fuel->
 Scan.LoopEval(Scan.listStep start old)(skipn i b)(acc,wantItem)
 (erase b(loopFuel fuel b i acc wantItem)).
Proof.
 induction fuel as[|fuel ih];intros b i acc wantItem enough.
 - cbn[loopFuel erase];rewrite ScanCursor.suffix_end by lia;apply Scan.eval_done;reflexivity.
 - cbn[loopFuel];destruct(i<?length b)eqn:inside.
   + apply Nat.ltb_lt in inside;pose proof(ScanCursor.suffix_cons b i inside)as suffix.
     destruct(Scan.isWs(ScanCursor.byteAt b i))eqn:ws.
     * eapply Scan.eval_next with(rest:=skipn(S i)b)(st':=(acc,wantItem)).
       -- rewrite suffix;cbn[Scan.listStep];rewrite ws;reflexivity.
       -- rewrite suffix;cbn[length];lia.
       -- apply ih;lia.
     * destruct(ScanCursor.byteAt b i=?93)eqn:close.
       -- apply Scan.eval_done;rewrite suffix;cbn[Scan.listStep];rewrite ws,close.
          destruct(wantItem&&negb(length acc=?0));cbn[erase];rewrite ?suffix;reflexivity.
       -- destruct(ScanCursor.byteAt b i=?44)eqn:comma.
          ++ destruct wantItem.
             ** apply Scan.eval_done;rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma;cbn[erase];rewrite suffix;reflexivity.
             ** eapply Scan.eval_next with(rest:=skipn(S i)b)(st':=(acc,true)).
                --- rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma;reflexivity.
                --- rewrite suffix;cbn[length];lia.
                --- apply ih;lia.
          ++ destruct(start(ScanCursor.byteAt b i))eqn:digit.
             ** destruct wantItem;cbn[negb].
                --- pose proof(agreement b i)as reading.
                    destruct(reader b i)as[value endpoint|tag position]eqn:read_result.
                    +++ destruct(i<?endpoint)eqn:advance.
                        *** apply Nat.ltb_lt in advance;eapply Scan.eval_next with(rest:=skipn endpoint b)(st':=(value::acc,false)).
                            ---- rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[negb].
                                 rewrite <-suffix,<-reading;reflexivity.
                            ---- rewrite !length_skipn;lia.
                            ---- apply ih;lia.
                        *** apply Nat.ltb_ge in advance;eapply Scan.eval_stalled with(rest:=skipn endpoint b)(st':=(value::acc,false)).
                            ---- rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[negb].
                                 rewrite <-suffix,<-reading;reflexivity.
                            ---- rewrite !length_skipn;lia.
                    +++ apply Scan.eval_done;rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[negb].
                        rewrite <-suffix,<-reading;reflexivity.
                --- apply Scan.eval_done;rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[negb erase];rewrite suffix;reflexivity.
             ** apply Scan.eval_done;rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[erase];rewrite suffix;reflexivity.
   + apply Nat.ltb_ge in inside;cbn[erase];rewrite ScanCursor.suffix_end by assumption;apply Scan.eval_done;reflexivity.
Qed.
Theorem loop_refines:forall b i acc wantItem,erase b(scanListLoop b i acc wantItem)=
 Scan.run(Scan.listStep start old)(skipn i b)(acc,wantItem).
Proof. intros;symmetry;apply Scan.run_complete;apply loopFuel_eval;lia. Qed.
Lemma nonopening:forall c rest,c<>91->(Scan.naiveList start old)(c::rest)=err expectedList(c::rest).
Proof.
 intros c rest different;unfold Scan.naiveList.
 do 91(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanList b i)=(Scan.naiveList start old)(skipn i b).
Proof.
 intros b i;unfold scanList;destruct(skipn i b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b i),suffix;cbn[nth Nat.eqb erase];rewrite suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b i c rest suffix)as[head tail].
   rewrite head;destruct(c=?91)eqn:open.
   + apply Nat.eqb_eq in open;rewrite open;rewrite loop_refines,tail;reflexivity.
   + apply Nat.eqb_neq in open;rewrite nonopening by assumption;cbn[erase];rewrite suffix;reflexivity.
Qed.
End Item.
End ScanCursorList.
Print Assumptions ScanCursorList.refines.
