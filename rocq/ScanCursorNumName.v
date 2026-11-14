(** Direct Fast.lean numeric-name object loop: exact key/colon/duplicate
    precedence, the two numeric slots, masks, and source progress tests. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyProof ScanFastKeyCorrespondence
 ScanCursorNumber ScanCursorWord ScanCursorNatList ScanCursorValue ScanCursorQuotedNat ScanLoopFinish.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorNumName.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(seen n pre:nat):Result NameRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then
   let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel fuel b(S i)wantMember seen n pre
   else if c=?125 then
     if wantMember&&negb(seen=?0)then Failure expectedKey i
     else if negb(Nat.land seen 3=?3)then Failure missingKey i
     else Success(NRNum pre n)(S i)
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true seen n pre
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in
     let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else
     if v=?i then Failure expectedColon i else
     match ScanFastKey.keyAt b i(ke-(i+1))with
     |kI=>if negb(Nat.land seen 1=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 1)(ScanCursorWord.readNatAt b v e)pre
       else Failure noProgress i
     |kPre=>if negb(Nat.land seen 2=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel fuel b e false(Nat.lor seen 2)n(ScanCursorWord.readNatAt b v e)
       else Failure noProgress i
     |_=>Failure unknownKey i end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanNumNameLoop(b:Bytes)(i:nat)(wantMember:bool)(seen n pre:nat):Result NameRec:=
 loopFuel(length b-i)b i wantMember seen n pre.
Definition scanNumName(b:Bytes)(i:nat):Result NameRec:=
 if ScanCursor.byteAt b i=?123 then scanNumNameLoop b(S i)true 0 0 0 else Failure expectedObject i.
Definition finish(st:nat*nat):NameRec:=NRNum(snd st)(fst st).
Definition step:=ScanLoopFinish.step finish(Scan.objectStep Scan.numNameFields 3).
Lemma number_bounds:forall b i,i<=length b->ScanCursorNumber.numEnd b i<>i->
 i<ScanCursorNumber.numEnd b i/\ScanCursorNumber.numEnd b i<=length b.
Proof.
 intros b i inside nonempty;pose proof(ScanCursorWord.numEnd_selected b i nonempty)as selected.
 rewrite selected in nonempty|-*;pose proof(ScanCursor.skip_bounds Scan.isDigit b i)as[lo hi].
 rewrite Nat.max_r in hi by lia;unfold ScanCursor.skipDigits in *;lia.
Qed.
Ltac object_prefix suffix ws close comma quote keybody valuebody classifier :=
 unfold step,ScanLoopFinish.step;rewrite suffix;cbn[Scan.objectStep];
 rewrite ws,close,comma,quote;cbn[negb];rewrite keybody,valuebody,<-classifier;
 cbn[Scan.numNameFields Scan.slotMask Scan.slotRead Scan.slotOf].
Theorem loopFuel_eval:forall fuel b i want seen n pre,length b-i<=fuel->
 Scan.LoopEval step(skipn i b)(Scan.mkObjState want seen(n,pre))
 (erase b(loopFuel fuel b i want seen n pre)).
Proof.
 induction fuel as[|fuel ih];intros b i want seen n pre enough.
 - cbn[loopFuel erase];rewrite ScanCursor.suffix_end by lia;apply Scan.eval_done;reflexivity.
 - cbn[loopFuel];destruct(i<?length b)eqn:inside.
   + apply Nat.ltb_lt in inside;pose proof(ScanCursor.suffix_cons b i inside)as suffix.
     destruct(Scan.isWs(ScanCursor.byteAt b i))eqn:ws.
     * eapply Scan.eval_next with(rest:=skipn(S i)b)(st':=Scan.mkObjState want seen(n,pre)).
       -- unfold step,ScanLoopFinish.step;rewrite suffix;cbn[Scan.objectStep];rewrite ws;reflexivity.
       -- rewrite suffix;cbn[length];lia.
       -- apply ih;lia.
     * destruct(ScanCursor.byteAt b i=?125)eqn:close.
       -- apply Scan.eval_done;unfold step,ScanLoopFinish.step;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close.
          destruct(want&&negb(seen=?0));[cbn[erase];rewrite suffix;reflexivity|].
          destruct(negb(Nat.land seen 3=?3));cbn[erase resultMap finish fst snd];rewrite ?suffix;reflexivity.
       -- destruct(ScanCursor.byteAt b i=?44)eqn:comma.
          ++ destruct want.
             ** apply Scan.eval_done;unfold step,ScanLoopFinish.step;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma;cbn[erase];rewrite suffix;reflexivity.
             ** eapply Scan.eval_next with(rest:=skipn(S i)b)(st':=Scan.mkObjState true seen(n,pre)).
                --- unfold step,ScanLoopFinish.step;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma;reflexivity.
                --- rewrite suffix;cbn[length];lia.
                --- apply ih;lia.
          ++ destruct(ScanCursor.byteAt b i=?34)eqn:quote.
             ** destruct want;cbn[negb].
                --- pose proof(ScanCursorKey.keyEnd_exact b(i+1)ltac:(lia))as keybody.
                    rewrite(Nat.add_1_r i)in keybody at 1.
                    destruct(ScanCursorKey.keyEnd b(i+1)=?0)eqn:key_failed.
                    +++ cbn zeta in keybody;rewrite key_failed in keybody.
                        apply Scan.eval_done;unfold step,ScanLoopFinish.step;rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma,quote;cbn[negb].
                        rewrite keybody;cbn[erase];rewrite suffix;reflexivity.
                    +++ apply Nat.eqb_neq in key_failed.
                        destruct(ScanCursorKey.keyEnd_bounds b(i+1)key_failed)as[key_lo key_hi].
                        assert(key_bool:(ScanCursorKey.keyEnd b(i+1)=?0)=false)by(apply Nat.eqb_neq;assumption).
                        cbn zeta in keybody;rewrite key_bool in keybody.
                        pose proof(ScanCursorValue.refines b i(ScanCursorKey.keyEnd b(i+1))ltac:(lia)key_hi)as valuebody.
                        replace(ScanCursorKey.keyEnd b(i+1)+1)with(S(ScanCursorKey.keyEnd b(i+1)))in valuebody by lia.
                        destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i)eqn:value_failed.
                        *** apply Scan.eval_done;unfold step,ScanLoopFinish.step.
                            rewrite suffix;cbn[Scan.objectStep];rewrite ws,close,comma,quote;cbn[negb].
                            rewrite keybody,valuebody;cbn[erase];rewrite suffix;reflexivity.
                        *** apply Nat.eqb_neq in value_failed.
                            destruct(ScanCursorValue.bounds b i(ScanCursorKey.keyEnd b(i+1))ltac:(lia)key_hi value_failed)as[value_lo value_hi].
                            assert(value_bool:(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i)=false)by(apply Nat.eqb_neq;assumption).
                            set(v:=ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))in *.
                            pose proof(ScanFastKeyCorrespondence.keyAt_refines b i(ScanCursorKey.keyEnd b(i+1)-(i+1))ltac:(lia))as classifier.
                            unfold ScanFastKeyProof.slice in classifier.
                            remember(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)))as key eqn:classified.
                            (* Each actual slot keeps its source mask/update and numeric progress check. *)
                            destruct key.
                            all: try solve[apply Scan.eval_done;object_prefix suffix ws close comma quote keybody valuebody classifier;
                              cbn[erase resultMap];rewrite suffix;reflexivity].
                            all: match goal with|-context[if negb(Nat.land ?bits ?mask=?0)then _ else _]=>
                              destruct(negb(Nat.land bits mask=?0))eqn:duplicate end.
                            all: try solve[apply Scan.eval_done;object_prefix suffix ws close comma quote keybody valuebody classifier;
                              rewrite duplicate;cbn[erase resultMap];rewrite suffix;reflexivity].
                            all: destruct(ScanCursorNumber.numEnd b v=?v)eqn:empty.
                            all: try solve[apply Nat.eqb_eq in empty;apply Scan.eval_done;
                              object_prefix suffix ws close comma quote keybody valuebody classifier;
                              rewrite duplicate;cbn[Scan.slotRead Scan.slotOf];
                              rewrite(ScanCursorNatList.number_failed b v empty);reflexivity].
                            all: apply Nat.eqb_neq in empty;
                              destruct(number_bounds b v value_hi empty)as[number_lo number_hi];
                              assert(advance:(i<?ScanCursorNumber.numEnd b v)=true)by(apply Nat.ltb_lt;lia);
                              rewrite advance;eapply Scan.eval_next.
                            all: try solve[object_prefix suffix ws close comma quote keybody valuebody classifier;
                              rewrite duplicate;cbn[Scan.slotRead Scan.slotOf];
                              rewrite(ScanCursorNatList.number_success b v empty);reflexivity].
                            all: try solve[rewrite !length_skipn;lia].
                            all: apply ih;lia.
                --- apply Scan.eval_done;unfold step,ScanLoopFinish.step;rewrite suffix;cbn[Scan.objectStep];
                    rewrite ws,close,comma,quote;cbn[negb erase];rewrite suffix;reflexivity.
             ** apply Scan.eval_done;unfold step,ScanLoopFinish.step;rewrite suffix;cbn[Scan.objectStep];
                rewrite ws,close,comma,quote;cbn[erase];rewrite suffix;reflexivity.
   + apply Nat.ltb_ge in inside;cbn[erase];rewrite ScanCursor.suffix_end by assumption;apply Scan.eval_done;reflexivity.
Qed.
Theorem loop_refines:forall b i want seen n pre,erase b(scanNumNameLoop b i want seen n pre)=
 resultMap finish(Scan.run(Scan.objectStep Scan.numNameFields 3)(skipn i b)(Scan.mkObjState want seen(n,pre))).
Proof.
 intros;rewrite <-ScanLoopFinish.run;change(erase b(scanNumNameLoop b i want seen n pre)=
 Scan.run step(skipn i b)(Scan.mkObjState want seen(n,pre))).
 symmetry;apply Scan.run_complete;apply loopFuel_eval;lia.
Qed.
Lemma nonopening:forall c rest,c<>123->Scan.naiveNumName(c::rest)=err expectedObject(c::rest).
Proof.
 intros c rest different;unfold Scan.naiveNumName,Scan.naiveObject.
 do 123(destruct c as[|c];[reflexivity|]);destruct c as[|c];[contradiction|reflexivity].
Qed.
Theorem refines:forall b i,erase b(scanNumName b i)=Scan.naiveNumName(skipn i b).
Proof.
 intros b i;unfold scanNumName;destruct(skipn i b)as[|c rest]eqn:suffix.
 - rewrite(ScanCursorQuotedNat.suffix_byte b i),suffix;cbn[nth Nat.eqb erase];rewrite suffix;reflexivity.
 - destruct(ScanCursor.suffix_head b i c rest suffix)as[head tail].
   rewrite head;destruct(c=?123)eqn:open.
   + apply Nat.eqb_eq in open;rewrite open;rewrite loop_refines,tail;reflexivity.
   + apply Nat.eqb_neq in open;rewrite nonopening by assumption;cbn[erase];rewrite suffix;reflexivity.
Qed.
Example reversed_keys:scanNumName[123;34;112;114;101;34;58;55;44;34;105;34;58;50;125]0=
 Success(NRNum 7 2)15.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_before_bad_number:scanNumName[123;34;105;34;58;49;44;34;105;34;58;120;125]0=
 Failure duplicateKey 7.
Proof. vm_compute;reflexivity. Qed.
End ScanCursorNumName.
Print Assumptions ScanCursorNumName.loop_refines.
Print Assumptions ScanCursorNumName.refines.
