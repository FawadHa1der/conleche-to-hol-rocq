(** Indexed top-level control, with the actual index-kind state and an exact
    concrete payload-reader correspondence supplied by ScanCursorPayload. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey
 ScanFastKeyProof ScanFastKeyCorrespondence ScanCursorNumber ScanCursorWord ScanCursorValue.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorLineControl.
Definition index(code value:nat):option(IdxKey*nat):=match code with
 |1=>Some(IdxIn,value)|2=>Some(IdxIl,value)|3=>Some(IdxIe,value)|_=>None end.
Definition kind(key:IdxKey):nat:=match key with IdxIn=>1|IdxIl=>2|IdxIe=>3 end.
Lemma index_kind:forall key value,index(kind key)value=Some(key,value).
Proof. intros[];reflexivity. Qed.
Lemma kind_bound:forall key,kind key<=3.
Proof. intros[];cbn;lia. Qed.
Definition PayloadsRefine(readers:Key->option(Bytes->nat->Result LinePayload)):Prop:=
 forall key,match readers key,Scan.payloadParser key with
 |Some current,Some old=>forall b i,erase b(current b i)=old(skipn i b)
 |None,None=>True|_,_=>False end.
Fixpoint loopFuel(readers:Key->option(Bytes->nat->Result LinePayload))(fuel:nat)
 (b:Bytes)(i:nat)(wantMember:bool)(idxKind idx:nat)(pl:LinePayload):Result LineRec:=
 match fuel with
 |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
   if Scan.isWs c then loopFuel readers fuel b(S i)wantMember idxKind idx pl
   else if c=?125 then
     if wantMember&&(negb(idxKind=?0)||negb(isAbsent pl))then Failure expectedKey i else
     match pl,idxKind with
     |LPName r,1=>Success(LRName idx r)(S i)
     |LPLevel r,2=>Success(LRLevel idx r)(S i)
     |LPExpr r,3=>Success(LRExpr idx r)(S i)
     |LPDecl d,0=>Success(LRDecl d)(S i)
     |LPHeader,0=>Success LRHeader(S i)
     |LPAbsent,_=>Failure missingKey i|_,_=>Failure mixedKeys i end
   else if c=?44 then
     if wantMember then Failure expectedKey i else loopFuel readers fuel b(S i)true idxKind idx pl
   else if c=?34 then
     if negb wantMember then Failure expectedComma i else
     let ke:=ScanCursorKey.keyEnd b(i+1)in let v:=ScanCursorValue.valueAt b i ke in
     if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else
     let key:=ScanFastKey.keyAt b i(ke-(i+1))in
     match Scan.indexKey key with
     |Some ik=>if negb(idxKind=?0)then Failure duplicateKey i else
       let e:=ScanCursorNumber.numEnd b v in
       if e=?v then Failure expectedNat v else
       if i<?e then loopFuel readers fuel b e false(kind ik)(ScanCursorWord.readNatAt b v e)pl
       else Failure noProgress i
     |None=>match readers key with
       |None=>Failure unknownKey i
       |Some parse=>if negb(isAbsent pl)then Failure duplicateKey i else
         match parse b v with
         |Failure tag position=>Failure tag position
         |Success payload e=>if i<?e then loopFuel readers fuel b e false idxKind idx payload
           else Failure noProgress i end end end
   else Failure expectedComma i
   else Failure expectedComma i
 end.
Definition scanLoop readers b i want idxKind idx pl:=loopFuel readers(length b-i)b i want idxKind idx pl.
Ltac prefix suffix ws close comma quote keybody valuebody classifier:=
 rewrite suffix;cbn[Scan.lineStep];rewrite ws,close,comma,quote;cbn[negb];
 rewrite keybody,valuebody,<-classifier.
Theorem loopFuel_eval:forall readers,PayloadsRefine readers->forall fuel b i want idxKind idx pl,
 length b-i<=fuel->idxKind<=3->
 Scan.LoopEval Scan.lineStep(skipn i b)(Scan.mkLineState want(index idxKind idx)pl)
 (erase b(loopFuel readers fuel b i want idxKind idx pl)).
Proof.
 intros readers agreement fuel;induction fuel as[|fuel ih];intros b i want idxKind idx pl enough bounded.
 - cbn[loopFuel erase];rewrite ScanCursor.suffix_end by lia;apply Scan.eval_done;reflexivity.
 - cbn[loopFuel];destruct(i<?length b)eqn:inside.
   + apply Nat.ltb_lt in inside;pose proof(ScanCursor.suffix_cons b i inside)as suffix.
     destruct(Scan.isWs(ScanCursor.byteAt b i))eqn:ws.
     * eapply Scan.eval_next with(rest:=skipn(S i)b)(st':=Scan.mkLineState want(index idxKind idx)pl).
       -- rewrite suffix;cbn[Scan.lineStep];rewrite ws;reflexivity.
       -- rewrite suffix;cbn[length];lia.
       -- apply ih;lia.
     * destruct(ScanCursor.byteAt b i=?125)eqn:close.
       -- apply Scan.eval_done;rewrite suffix;cbn[Scan.lineStep];rewrite ws,close.
          destruct idxKind as[|[|[|[|too_large]]]];try lia;destruct pl;destruct want;cbn[index isAbsent negb Nat.eqb orb andb erase];rewrite ?suffix;reflexivity.
       -- destruct(ScanCursor.byteAt b i=?44)eqn:comma.
          ++ destruct want.
             ** apply Scan.eval_done;rewrite suffix;cbn[Scan.lineStep];rewrite ws,close,comma;cbn[erase];rewrite suffix;reflexivity.
             ** eapply Scan.eval_next with(rest:=skipn(S i)b)(st':=Scan.mkLineState true(index idxKind idx)pl).
                --- rewrite suffix;cbn[Scan.lineStep];rewrite ws,close,comma;reflexivity.
                --- rewrite suffix;cbn[length];lia.
                --- apply ih;lia.
          ++ destruct(ScanCursor.byteAt b i=?34)eqn:quote.
             ** destruct want;cbn[negb].
                --- pose proof(ScanCursorKey.keyEnd_exact b(i+1)ltac:(lia))as keybody.
                    rewrite(Nat.add_1_r i)in keybody at 1.
                    destruct(ScanCursorKey.keyEnd b(i+1)=?0)eqn:key_failed.
                    +++ cbn zeta in keybody;rewrite key_failed in keybody;apply Scan.eval_done.
                        rewrite suffix;cbn[Scan.lineStep];rewrite ws,close,comma,quote;cbn[negb].
                        rewrite keybody;cbn[erase];rewrite suffix;reflexivity.
                    +++ apply Nat.eqb_neq in key_failed;destruct(ScanCursorKey.keyEnd_bounds b(i+1)key_failed)as[key_lo key_hi].
                        assert(key_bool:(ScanCursorKey.keyEnd b(i+1)=?0)=false)by(apply Nat.eqb_neq;assumption).
                        cbn zeta in keybody;rewrite key_bool in keybody.
                        pose proof(ScanCursorValue.refines b i(ScanCursorKey.keyEnd b(i+1))ltac:(lia)key_hi)as valuebody.
                        replace(ScanCursorKey.keyEnd b(i+1)+1)with(S(ScanCursorKey.keyEnd b(i+1)))in valuebody by lia.
                        destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i)eqn:value_failed.
                        *** apply Scan.eval_done;rewrite suffix;cbn[Scan.lineStep];rewrite ws,close,comma,quote;cbn[negb].
                            rewrite keybody,valuebody;cbn[erase];rewrite suffix;reflexivity.
                        *** pose proof(ScanFastKeyCorrespondence.keyAt_refines b i(ScanCursorKey.keyEnd b(i+1)-(i+1))ltac:(lia))as classifier.
                            unfold ScanFastKeyProof.slice in classifier.
                            set(v:=ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))in *.
                            remember(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)))as key eqn:classified.
                            destruct(Scan.indexKey key)as[ik|]eqn:index_key.
                            **** destruct(negb(idxKind=?0))eqn:duplicate.
                                 ----- apply negb_true_iff,Nat.eqb_neq in duplicate;apply Scan.eval_done.
                                       prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key.
                                       destruct idxKind as[|[|[|[|too_large]]]];try lia;cbn[index erase];rewrite suffix;reflexivity.
                                 ----- apply negb_false_iff,Nat.eqb_eq in duplicate;subst idxKind.
                                       pose proof(ScanCursorWord.number_refines b v)as number;unfold ScanCursorWord.number in number.
                                       destruct(ScanCursorNumber.numEnd b v=?v)eqn:empty.
                                       +++++ cbn[option_map]in number;apply Scan.eval_done.
                                             prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key;cbn[index];rewrite <-number;reflexivity.
                                       +++++ cbn[option_map]in number;destruct(i<?ScanCursorNumber.numEnd b v)eqn:advance.
                                             ****** apply Nat.ltb_lt in advance;eapply Scan.eval_next with(rest:=skipn(ScanCursorNumber.numEnd b v)b)
                                               (st':=Scan.mkLineState false(index(kind ik)(ScanCursorWord.readNatAt b v(ScanCursorNumber.numEnd b v)))pl).
                                                    ------- prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key;cbn[index];rewrite <-number,index_kind;reflexivity.
                                                    ------- rewrite !length_skipn;lia.
                                                    ------- apply ih;[lia|apply kind_bound].
                                             ****** apply Nat.ltb_ge in advance;eapply Scan.eval_stalled with(rest:=skipn(ScanCursorNumber.numEnd b v)b)
                                               (st':=Scan.mkLineState false(Some(ik,ScanCursorWord.readNatAt b v(ScanCursorNumber.numEnd b v)))pl).
                                                    ------- prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key;cbn[index];rewrite <-number;reflexivity.
                                                    ------- rewrite !length_skipn;lia.
                            **** specialize(agreement key).
                                 destruct(readers key)as[parse|]eqn:selected;destruct(Scan.payloadParser key)as[old|]eqn:previous;try contradiction.
                                 ----- destruct(negb(isAbsent pl))eqn:duplicate.
                                       +++++ apply Scan.eval_done;prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key,previous,duplicate;cbn[erase];rewrite suffix;reflexivity.
                                       +++++ pose proof(agreement b v)as reading;destruct(parse b v)as[payload endpoint|tag position]eqn:read_result.
                                             ****** destruct(i<?endpoint)eqn:advance.
                                                    ------- apply Nat.ltb_lt in advance;eapply Scan.eval_next with(rest:=skipn endpoint b)(st':=Scan.mkLineState false(index idxKind idx)payload).
                                                            ++++++++ prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key,previous,duplicate,<-reading;reflexivity.
                                                            ++++++++ rewrite !length_skipn;lia.
                                                            ++++++++ apply ih;lia.
                                                    ------- apply Nat.ltb_ge in advance;eapply Scan.eval_stalled with(rest:=skipn endpoint b)(st':=Scan.mkLineState false(index idxKind idx)payload).
                                                            ++++++++ prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key,previous,duplicate,<-reading;reflexivity.
                                                            ++++++++ rewrite !length_skipn;lia.
                                             ****** apply Scan.eval_done;prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key,previous,duplicate,<-reading;reflexivity.
                                 ----- apply Scan.eval_done;prefix suffix ws close comma quote keybody valuebody classifier;rewrite index_key,previous;cbn[erase];rewrite suffix;reflexivity.
                --- apply Scan.eval_done;rewrite suffix;cbn[Scan.lineStep];rewrite ws,close,comma,quote;cbn[negb erase];rewrite suffix;reflexivity.
             ** apply Scan.eval_done;rewrite suffix;cbn[Scan.lineStep];rewrite ws,close,comma,quote;cbn[erase];rewrite suffix;reflexivity.
   + apply Nat.ltb_ge in inside;cbn[erase];rewrite ScanCursor.suffix_end by assumption;apply Scan.eval_done;reflexivity.
Qed.
Theorem loop_refines:forall readers,PayloadsRefine readers->forall b i want idxKind idx pl,idxKind<=3->
 erase b(scanLoop readers b i want idxKind idx pl)=Scan.run Scan.lineStep(skipn i b)(Scan.mkLineState want(index idxKind idx)pl).
Proof. intros;symmetry;apply Scan.run_complete;apply loopFuel_eval;auto. Qed.
End ScanCursorLineControl.
Print Assumptions ScanCursorLineControl.loop_refines.
