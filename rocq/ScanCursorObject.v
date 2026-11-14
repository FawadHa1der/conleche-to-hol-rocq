(** Common indexed slot-loop control, factored for checking the independently
    written Fast object loops. The callback relation is discharged by each
    concrete scalar/object reader; it is not a final parser assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey
 ScanFastKey ScanFastKeyProof ScanFastKeyCorrespondence ScanCursorValue ScanCursorQuotedNat.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorObject.
Record Slot(State:Type):Type:=mkSlot{mask:nat;read:Bytes->nat->State->Result State}.
Arguments mask{State} _.
Arguments read{State} _ _ _ _.
Definition FieldsRefine{State}(fields:Key->option(Slot State))(old:Key->option(Scan.Slot State)):Prop:=
 forall key,match fields key,old key with
 |None,None=>True
 |Some slot,Some prior=>mask slot=Scan.slotMask prior/\
   forall b i state,erase b(read slot b i state)=Scan.slotRead prior(skipn i b)state
 |_,_=>False end.
Fixpoint loopFuel{State}(fields:Key->option(Slot State))(required fuel:nat)
 (b:Bytes)(i:nat)(want:bool)(seen:nat)(state:State):Result State:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fields required fuel b(S i)want seen state
   else if c=?125 then
     if want&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen required=?required)then Failure missingKey i
     else Success state(S i)
   else if c=?44 then
     if want then Failure expectedKey i else loopFuel fields required fuel b(S i)true seen state
   else if c=?34 then
     if negb want then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else
     match fields(ScanFastKey.keyAt b i(ke-(i+1)))with
     |None=>Failure unknownKey i
     |Some slot=>if negb(Nat.land seen(mask slot)=?0)then Failure duplicateKey i else
       match read slot b v state with
       |Failure tag position=>Failure tag position
       |Success next endpoint=>if i<?endpoint then
         loopFuel fields required fuel b endpoint false(Nat.lor seen(mask slot))next
         else Failure noProgress i end end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanLoop{State}(fields:Key->option(Slot State))(required:nat)
 (b:Bytes)(i:nat)(want:bool)(seen:nat)(state:State):Result State:=
 loopFuel fields required(length b-i)b i want seen state.
Definition scanObject{State}(fields:Key->option(Slot State))(required:nat)
 (initial:State)(b:Bytes)(i:nat):Result State:=
 if ScanCursor.byteAt b i=?123 then scanLoop fields required b(S i)true 0 initial else Failure expectedObject i.
Ltac object_prefix suffix ws close comma quote keybody valuebody classifier :=
 rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma,quote;cbn[negb];
 rewrite keybody,valuebody,<-classifier.
Theorem loopFuel_eval:forall State fields old required,
 @FieldsRefine State fields old->forall fuel b i want seen state,length b-i<=fuel->
 Scan.LoopEval(Scan.objectStep old required)(skipn i b)(Scan.mkObjState want seen state)
 (erase b(loopFuel fields required fuel b i want seen state)).
Proof.
 intros State fields old required agreement fuel;induction fuel as[|fuel ih];intros b i want seen state enough.
 - cbn[loopFuel erase];rewrite ScanCursor.suffix_end by lia;apply Scan.eval_done;reflexivity.
 - cbn[loopFuel];destruct(i<?length b)eqn:inside.
   + apply Nat.ltb_lt in inside;pose proof(ScanCursor.suffix_cons b i inside)as suffix.
     destruct(Scan.isWs(ScanCursor.byteAt b i))eqn:ws.
     * eapply Scan.eval_next with(rest:=skipn(S i)b)(st':=Scan.mkObjState want seen state).
       -- rewrite suffix;cbn[Scan.objectStep];rewrite ws;reflexivity.
       -- rewrite suffix;cbn[length];lia.
       -- apply ih;lia.
     * destruct(ScanCursor.byteAt b i=?125)eqn:close.
       -- apply Scan.eval_done;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close.
          destruct(want&&negb(seen=?0));[cbn[erase];rewrite suffix;reflexivity|].
          destruct(negb(Nat.land seen required=?required));cbn[erase];rewrite ?suffix;reflexivity.
       -- destruct(ScanCursor.byteAt b i=?44)eqn:comma.
          ++ destruct want.
             ** apply Scan.eval_done;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma;cbn[erase];rewrite suffix;reflexivity.
             ** eapply Scan.eval_next with(rest:=skipn(S i)b)(st':=Scan.mkObjState true seen state).
                --- rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma;reflexivity.
                --- rewrite suffix;cbn[length];lia.
                --- apply ih;lia.
          ++ destruct(ScanCursor.byteAt b i=?34)eqn:quote.
             ** destruct want;cbn[negb].
                --- pose proof(ScanCursorKey.keyEnd_exact b(i+1)ltac:(lia))as keybody.
                    rewrite(Nat.add_1_r i)in keybody at 1.
                    destruct(ScanCursorKey.keyEnd b(i+1)=?0)eqn:key_failed.
                    +++ cbn zeta in keybody;rewrite key_failed in keybody;apply Scan.eval_done.
                        rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma,quote;cbn[negb].
                        rewrite keybody;cbn[erase];rewrite suffix;reflexivity.
                    +++ apply Nat.eqb_neq in key_failed.
                        destruct(ScanCursorKey.keyEnd_bounds b(i+1)key_failed)as[key_lo key_hi].
                        assert(key_bool:(ScanCursorKey.keyEnd b(i+1)=?0)=false)by(apply Nat.eqb_neq;assumption).
                        cbn zeta in keybody;rewrite key_bool in keybody.
                        pose proof(ScanCursorValue.refines b i(ScanCursorKey.keyEnd b(i+1))ltac:(lia)key_hi)as valuebody.
                        replace(ScanCursorKey.keyEnd b(i+1)+1)with(S(ScanCursorKey.keyEnd b(i+1)))in valuebody by lia.
                        destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i)eqn:value_failed.
                        *** apply Scan.eval_done;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma,quote;cbn[negb].
                            rewrite keybody,valuebody;cbn[erase];rewrite suffix;reflexivity.
                        *** pose proof(ScanFastKeyCorrespondence.keyAt_refines b i(ScanCursorKey.keyEnd b(i+1)-(i+1))ltac:(lia))as classifier.
                            unfold ScanFastKeyProof.slice in classifier.
                            set(v:=ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))in *.
                            remember(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)))as key eqn:classified.
                            specialize(agreement key).
                            destruct(fields key)as[slot|]eqn:selected;destruct(old key)as[prior|]eqn:previous;try contradiction.
                            **** destruct agreement as[mask_equal reading].
                                 destruct(negb(Nat.land seen(mask slot)=?0))eqn:duplicate.
                                 ----- apply Scan.eval_done;object_prefix suffix ws close comma quote keybody valuebody classifier.
                                       rewrite previous,<-mask_equal,duplicate;cbn[erase];rewrite suffix;reflexivity.
                                 ----- destruct(read slot b v state)as[next endpoint|tag position]eqn:read_result.
                                       +++++ pose proof(reading b v state)as read_equal;rewrite read_result in read_equal.
                                             destruct(i<?endpoint)eqn:advance.
                                             ****** apply Nat.ltb_lt in advance;eapply Scan.eval_next with(rest:=skipn endpoint b)
                                                (st':=Scan.mkObjState false(Nat.lor seen(mask slot))next).
                                                    ------- object_prefix suffix ws close comma quote keybody valuebody classifier.
                                                            rewrite previous,<-mask_equal,duplicate,<-read_equal;reflexivity.
                                                    ------- rewrite !length_skipn;lia.
                                                    ------- apply ih;lia.
                                             ****** apply Nat.ltb_ge in advance;eapply Scan.eval_stalled with(rest:=skipn endpoint b)
                                                (st':=Scan.mkObjState false(Nat.lor seen(mask slot))next).
                                                    ------- object_prefix suffix ws close comma quote keybody valuebody classifier.
                                                            rewrite previous,<-mask_equal,duplicate,<-read_equal;reflexivity.
                                                    ------- rewrite !length_skipn;lia.
                                       +++++ pose proof(reading b v state)as read_equal;rewrite read_result in read_equal.
                                             apply Scan.eval_done;object_prefix suffix ws close comma quote keybody valuebody classifier.
                                             rewrite previous,<-mask_equal,duplicate,<-read_equal;reflexivity.
                            **** apply Scan.eval_done;object_prefix suffix ws close comma quote keybody valuebody classifier.
                                 rewrite previous;cbn[erase];rewrite suffix;reflexivity.
                --- apply Scan.eval_done;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma,quote;cbn[negb erase];rewrite suffix;reflexivity.
             ** apply Scan.eval_done;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma,quote;cbn[erase];rewrite suffix;reflexivity.
   + apply Nat.ltb_ge in inside;cbn[erase];rewrite ScanCursor.suffix_end by assumption;apply Scan.eval_done;reflexivity.
Qed.
Theorem loop_refines:forall State fields old required,@FieldsRefine State fields old->forall b i want seen state,
 erase b(scanLoop fields required b i want seen state)=
 Scan.run(Scan.objectStep old required)(skipn i b)(Scan.mkObjState want seen state).
Proof. intros;symmetry;apply Scan.run_complete;apply loopFuel_eval;auto. Qed.
Definition mapResult{A B}(f:A->B)(r:Result A):Result B:=
 match r with Success value next=>Success(f value)next|Failure tag position=>Failure tag position end.
Lemma map_erase:forall A B(f:A->B)b r,erase b(mapResult f r)=resultMap f(erase b r).
Proof. intros;destruct r;reflexivity. Qed.
Definition slotOf{State A}(bit:nat)(scan:Bytes->nat->Result A)(put:A->State->State):Slot State:=
 mkSlot State bit(fun b i state=>mapResult(fun value=>put value state)(scan b i)).
Lemma slotOf_refines:forall State A bit scan oldScan put,
 (forall b i,erase b(scan b i)=oldScan(skipn i b))->
 forall b i state,erase b(read(@slotOf State A bit scan put)b i state)=
 Scan.slotRead(Scan.slotOf bit oldScan put)(skipn i b)state.
Proof.
 intros State A bit scan oldScan put correct b i state;cbn[slotOf read Scan.slotOf Scan.slotRead].
 rewrite map_erase,correct;reflexivity.
Qed.
Lemma nonopening:forall State fields required(initial:State)c rest,c<>123->
 Scan.naiveObject fields required initial(fun x=>x)(c::rest)=err expectedObject(c::rest).
Proof.
 intros State fields required initial c rest different;unfold Scan.naiveObject.
 do 123(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|reflexivity].
Qed.
Theorem refines:forall State fields old required,@FieldsRefine State fields old->forall initial b i,
 erase b(scanObject fields required initial b i)=Scan.naiveObject old required initial(fun x=>x)(skipn i b).
Proof.
 intros State fields old required agreement initial b i;unfold scanObject.
 destruct(skipn i b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b i),suffix;cbn[nth Nat.eqb erase];rewrite suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b i c rest suffix)as[head tail].
   rewrite head;destruct(c=?123)eqn:open.
   + apply Nat.eqb_eq in open;rewrite open;rewrite(loop_refines State fields old required agreement),tail.
     cbn[Scan.naiveObject];destruct(Scan.run(Scan.objectStep old required)rest(Scan.mkObjState true 0 initial));reflexivity.
   + apply Nat.eqb_neq in open;rewrite nonopening by assumption;cbn[erase];rewrite suffix;reflexivity.
Qed.
Theorem finished_refines:forall State A fields old required,@FieldsRefine State fields old->
 forall initial(finish:State->A)b i,erase b(mapResult finish(scanObject fields required initial b i))=
 Scan.naiveObject old required initial finish(skipn i b).
Proof.
 intros State A fields old required agreement initial finish b i.
 rewrite map_erase,(refines State fields old required agreement).
 unfold Scan.naiveObject;destruct(skipn i b)as[|c rest];[reflexivity|].
 do 123(destruct c as[|c];[reflexivity|]);destruct c as[|c];[|reflexivity].
 destruct(Scan.run(Scan.objectStep old required)rest(Scan.mkObjState true 0 initial));reflexivity.
Qed.
End ScanCursorObject.
Print Assumptions ScanCursorObject.loop_refines.
Print Assumptions ScanCursorObject.finished_refines.
