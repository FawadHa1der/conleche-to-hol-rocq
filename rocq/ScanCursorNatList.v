(** Direct indexed numeric-list control flow from Fast.lean. Internal fuel
    is the remaining array length, matching the source termination measure;
    the refinement holds for every fuel at least that bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorQuotedNat.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorNatList.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(acc:list nat)(wantItem:bool):Result(list nat):=
 match fuel with
 |0=>Failure expectedList i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)acc wantItem
   else if c=?93 then
     if wantItem&&negb(length acc=?0)then Failure expectedList i else Success(rev acc)(S i)
   else if c=?44 then
     if wantItem then Failure expectedList i else loopFuel fuel b(S i)acc true
   else if Scan.isDigit c then
     if negb wantItem then Failure expectedList i else
     let e:=ScanCursorNumber.numEnd b i in
     if e=?i then Failure expectedNat i
     else if i<?e then loopFuel fuel b e(ScanCursorWord.readNatAt b i e::acc)false
     else Failure noProgress i
   else Failure expectedList i
   else Failure expectedList i
 end.
Definition scanNatListLoop(b:Bytes)(i:nat)(acc:list nat)(wantItem:bool):Result(list nat):=
 loopFuel(length b-i)b i acc wantItem.
Definition scanNatList(b:Bytes)(i:nat):Result(list nat):=
 if ScanCursor.byteAt b i=?91 then scanNatListLoop b(S i)[]true else Failure expectedList i.
Lemma number_failed:forall b i,ScanCursorNumber.numEnd b i=i->
 Scan.naiveNat(skipn i b)=err expectedNat(skipn i b).
Proof.
 intros b i empty;pose proof(ScanCursorWord.number_refines b i)as eqn.
 unfold ScanCursorWord.number in eqn;rewrite empty,Nat.eqb_refl in eqn;cbn[option_map]in eqn.
 unfold Scan.naiveNat;rewrite <-eqn;reflexivity.
Qed.
Lemma number_success:forall b i,ScanCursorNumber.numEnd b i<>i->
 Scan.naiveNat(skipn i b)=ok(ScanCursorWord.readNatAt b i(ScanCursorNumber.numEnd b i))
 (skipn(ScanCursorNumber.numEnd b i)b).
Proof.
 intros b i nonempty;pose proof(ScanCursorWord.number_refines b i)as eqn.
 unfold ScanCursorWord.number in eqn.
 assert(test:(ScanCursorNumber.numEnd b i=?i)=false)by(apply Nat.eqb_neq;assumption).
 rewrite test in eqn;cbn[option_map]in eqn;unfold Scan.naiveNat;rewrite <-eqn;reflexivity.
Qed.
Lemma number_bounds:forall b i,i<length b->ScanCursorNumber.numEnd b i<>i->
 i<ScanCursorNumber.numEnd b i/\ScanCursorNumber.numEnd b i<=length b.
Proof.
 intros b i inside nonempty;pose proof(ScanCursorWord.numEnd_selected b i nonempty)as selected.
 rewrite selected in nonempty|-*.
 pose proof(ScanCursor.skip_bounds Scan.isDigit b i)as[lo hi].
 rewrite Nat.max_r in hi by lia;unfold ScanCursor.skipDigits in *;lia.
Qed.
Theorem loopFuel_eval:forall fuel b i acc wantItem,length b-i<=fuel->
 Scan.LoopEval(Scan.listStep Scan.isDigit Scan.naiveNat)(skipn i b)(acc,wantItem)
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
          ++ destruct(Scan.isDigit(ScanCursor.byteAt b i))eqn:digit.
             ** destruct wantItem;cbn[negb].
                --- destruct(ScanCursorNumber.numEnd b i=?i)eqn:empty.
                    +++ apply Nat.eqb_eq in empty;apply Scan.eval_done.
                        rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[negb].
                        rewrite <-suffix,number_failed by assumption;reflexivity.
                    +++ apply Nat.eqb_neq in empty.
                        destruct(number_bounds b i inside empty)as[progress last].
                        assert(advance:(i<?ScanCursorNumber.numEnd b i)=true)by(apply Nat.ltb_lt;assumption).
                        rewrite advance;eapply Scan.eval_next with(rest:=skipn(ScanCursorNumber.numEnd b i)b)
                          (st':=(ScanCursorWord.readNatAt b i(ScanCursorNumber.numEnd b i)::acc,false)).
                        *** rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[negb].
                            rewrite <-suffix,number_success by assumption;reflexivity.
                        *** rewrite !length_skipn;lia.
                        *** apply ih;lia.
                --- apply Scan.eval_done;rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[negb erase];rewrite suffix;reflexivity.
             ** apply Scan.eval_done;rewrite suffix;cbn[Scan.listStep];rewrite ws,close,comma,digit;cbn[erase];rewrite suffix;reflexivity.
   + apply Nat.ltb_ge in inside;cbn[erase];rewrite ScanCursor.suffix_end by assumption;apply Scan.eval_done;reflexivity.
Qed.
Theorem loop_refines:forall b i acc wantItem,erase b(scanNatListLoop b i acc wantItem)=
 Scan.run(Scan.listStep Scan.isDigit Scan.naiveNat)(skipn i b)(acc,wantItem).
Proof. intros;symmetry;apply Scan.run_complete;apply loopFuel_eval;lia. Qed.
Lemma nonopening:forall c rest,c<>91->Scan.naiveNatList(c::rest)=err expectedList(c::rest).
Proof.
 intros c rest different;unfold Scan.naiveNatList,Scan.naiveList.
 do 91(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanNatList b i)=Scan.naiveNatList(skipn i b).
Proof.
 intros b i;unfold scanNatList;destruct(skipn i b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b i),suffix;cbn[nth Nat.eqb erase];rewrite suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b i c rest suffix)as[head tail].
   rewrite head;destruct(c=?91)eqn:open.
   + apply Nat.eqb_eq in open;rewrite open;rewrite loop_refines,tail;reflexivity.
   + apply Nat.eqb_neq in open;rewrite nonopening by assumption;cbn[erase];rewrite suffix;reflexivity.
Qed.
Theorem loopFuel_bounds:forall fuel b i acc wantItem,i<=length b->
 match loopFuel fuel b i acc wantItem with
 |Success _ next=>i<next/\next<=length b
 |Failure _ position=>i<=position/\position<=length b end.
Proof.
 induction fuel as[|fuel ih];intros b i acc wantItem start;[cbn[loopFuel];auto|].
 cbn[loopFuel];destruct(i<?length b)eqn:inside;[apply Nat.ltb_lt in inside|auto].
 destruct(Scan.isWs(ScanCursor.byteAt b i))eqn:ws.
 - specialize(ih b(S i)acc wantItem ltac:(lia));destruct(loopFuel fuel b(S i)acc wantItem);cbn in *;lia.
 - destruct(ScanCursor.byteAt b i=?93)eqn:close.
   + destruct(wantItem&&negb(length acc=?0));split;lia.
   + destruct(ScanCursor.byteAt b i=?44)eqn:comma.
     * destruct wantItem;[auto|].
       specialize(ih b(S i)acc true ltac:(lia));destruct(loopFuel fuel b(S i)acc true);cbn in *;lia.
     * destruct(Scan.isDigit(ScanCursor.byteAt b i))eqn:digit;[|auto].
       destruct wantItem;cbn[negb];[|auto].
       destruct(ScanCursorNumber.numEnd b i=?i)eqn:empty;[auto|].
       apply Nat.eqb_neq in empty;destruct(number_bounds b i inside empty)as[progress last].
       destruct(i<?ScanCursorNumber.numEnd b i);[|auto].
       specialize(ih b(ScanCursorNumber.numEnd b i)
         (ScanCursorWord.readNatAt b i(ScanCursorNumber.numEnd b i)::acc)false last).
       destruct(loopFuel fuel b(ScanCursorNumber.numEnd b i)
         (ScanCursorWord.readNatAt b i(ScanCursorNumber.numEnd b i)::acc)false);cbn in *;lia.
Qed.
End ScanCursorNatList.
Print Assumptions ScanCursorNatList.loop_refines.
Print Assumptions ScanCursorNatList.refines.
Print Assumptions ScanCursorNatList.loopFuel_bounds.
