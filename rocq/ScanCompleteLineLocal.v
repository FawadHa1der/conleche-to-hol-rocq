(** The complete recognizer is local to its first newline. Success consumes
    that newline; every error has the same tag and prefix-relative position,
    independently of all bytes after the newline. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanLineLocal ScanScalarLocal ScanPayloadLocal ScanCursorLineForward.
Import ListNotations ScanTypes ScanLineLocal.
Unset Implicit Arguments.
Module ScanCompleteLineLocal.
Theorem step:forall l st,~In 10 l->StepAt Scan.lineStep l st.
Proof.
 intros l[want idx pl]none;destruct l as[|c rest].
 - exists(Scan.Finished(err expectedComma[]));split;[apply suffix_refl|reflexivity].
 - destruct(Scan.isWs c)eqn:ws.
   + exists(Scan.Continue rest(Scan.mkLineState want idx pl));split;[apply suffix_cons|intro x;cbn[app Scan.lineStep];rewrite ws;reflexivity].
   + destruct(c=?125)eqn:close.
     * exists(Scan.lineStep(c::rest)(Scan.mkLineState want idx pl));split.
       -- cbn[Scan.lineStep];rewrite ws,close.
          destruct(want&&((match idx with Some _=>true|None=>false end)||negb(isAbsent pl)));[apply suffix_refl|].
          destruct pl;destruct idx as[[ik i]|];try destruct ik;cbn[stepRest resultRest];first[apply suffix_refl|apply suffix_cons].
       -- intro x;cbn[app Scan.lineStep];rewrite ws,close.
          destruct(want&&((match idx with Some _=>true|None=>false end)||negb(isAbsent pl)));[reflexivity|].
          destruct pl;destruct idx as[[ik i]|];try destruct ik;reflexivity.
     * destruct(c=?44)eqn:comma.
       -- destruct want.
          ++ exists(Scan.Finished(err expectedKey(c::rest)));split;[apply suffix_refl|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma;reflexivity].
          ++ exists(Scan.Continue rest(Scan.mkLineState true idx pl));split;[apply suffix_cons|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma;reflexivity].
       -- destruct(c=?34)eqn:quote.
          2:{exists(Scan.Finished(err expectedComma(c::rest)));split;[apply suffix_refl|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote;reflexivity]. }
          destruct want.
          2:{exists(Scan.Finished(err expectedComma(c::rest)));split;[apply suffix_refl|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote;reflexivity]. }
          destruct(ScanScalarLocal.key rest)as[failed|[key[r1[suffix1 readkey]]]].
          1:{exists(Scan.Finished(err expectedKey(c::rest)));split;[apply suffix_refl|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,failed;reflexivity]. }
          destruct(ScanScalarLocal.value r1)as[failed|[lv[suffix2 readvalue]]].
          1:{exists(Scan.Finished(err expectedColon(c::rest)));split;[apply suffix_refl|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,readkey,failed;reflexivity]. }
          assert(lv_suffix:Suffix lv(c::rest))by(eapply suffix_trans;[exact suffix2|eapply suffix_trans;[exact suffix1|apply suffix_cons]]).
          destruct(Scan.indexKey(Scan.keyOf key))as[ik|]eqn:index.
          ++ destruct idx as[present|].
             1:{exists(Scan.Finished(err duplicateKey(c::rest)));split;[apply suffix_refl|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,readkey,readvalue,index;reflexivity]. }
             destruct(ScanScalarLocal.number lv)as[failed|[n[r[suffix3 readnumber]]]].
             ** exists(Scan.Finished(err expectedNat lv));split;[exact lv_suffix|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,readkey,readvalue,index,failed;reflexivity].
             ** exists(Scan.Continue r(Scan.mkLineState false(Some(ik,n))pl));split.
                --- eapply suffix_trans;[exact suffix3|exact lv_suffix].
                --- intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,readkey,readvalue,index,readnumber;reflexivity.
          ++ destruct(Scan.payloadParser(Scan.keyOf key))as[parse|]eqn:selected.
             2:{exists(Scan.Finished(err unknownKey(c::rest)));split;[apply suffix_refl|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,readkey,readvalue,index,selected;reflexivity]. }
             destruct(negb(isAbsent pl))eqn:duplicate.
             1:{exists(Scan.Finished(err duplicateKey(c::rest)));split;[apply suffix_refl|intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,readkey,readvalue,index,selected,duplicate;reflexivity]. }
             destruct(ScanPayloadLocal.payload _ _ selected lv(suffix_no_newline lv(c::rest)lv_suffix none))as[[payload r|tag r][suffix3 readpayload]].
             ** exists(Scan.Continue r(Scan.mkLineState false idx payload));split.
                --- eapply suffix_trans;[exact suffix3|exact lv_suffix].
                --- intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,readkey,readvalue,index,selected,duplicate,readpayload;reflexivity.
             ** exists(Scan.Finished(err tag r));split.
                --- eapply suffix_trans;[exact suffix3|exact lv_suffix].
                --- intro x;cbn[app Scan.lineStep];rewrite ws,close,comma,quote,readkey,readvalue,index,selected,duplicate,readpayload;reflexivity.
Qed.
Theorem line_loop:forall st,Holds(fun l=>Scan.run Scan.lineStep l st).
Proof. apply loop;exact step. Qed.
Lemma head_not_newline:forall c rest,~In 10(c::rest)->(c=?10)=false.
Proof. intros c rest none;apply Nat.eqb_neq;intro E;apply none;left;exact E. Qed.
Theorem line:forall l,~In 10 l->
 (exists value,forall x,Scan.naiveLine(l++10::x)=ok(value,Some x)x)\/
 (exists tag rest,Suffix rest l/\forall x,Scan.naiveLine(l++10::x)=err tag(rest++10::x)).
Proof.
 intros l none;pose proof(suffix_drop Scan.isWs l)as dropped_suffix.
 destruct(Scan.dropWhile Scan.isWs l)as[|c input]eqn:dropped.
 - left;exists LRBlank;intro x;rewrite ScanCursorLineForward.naiveLine_head,drop_append by reflexivity;rewrite dropped;reflexivity.
 - pose proof(suffix_no_newline(c::input)l dropped_suffix none)as inner_none.
   pose proof(head_not_newline c input inner_none)as notnew.
   destruct(c=?123)eqn:open.
   + destruct(line_loop(Scan.mkLineState true None LPAbsent)input(no_newline_tail c input inner_none))as[[value r|tag r][suffix same]].
     * assert(r_suffix:Suffix r l)by(eapply suffix_trans;[exact suffix|eapply suffix_trans;[apply suffix_cons|exact dropped_suffix]]).
       pose proof(suffix_drop Scan.isWs r)as tail_suffix.
       destruct(Scan.dropWhile Scan.isWs r)as[|d tail]eqn:remaining.
       -- left;exists value;intro x;rewrite ScanCursorLineForward.naiveLine_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite ScanCursorLineForward.head_cons,notnew,open.
          unfold ScanCursorLineForward.bodyList;rewrite same;cbn[lift];unfold ScanCursorLineForward.finishList;rewrite drop_append by reflexivity;rewrite remaining;reflexivity.
       -- assert(outside:Suffix(d::tail)l)by(eapply suffix_trans;[exact tail_suffix|exact r_suffix]).
          pose proof(head_not_newline d tail(suffix_no_newline(d::tail)l outside none))as notnew2.
          right;exists trailing,(d::tail);split;[exact outside|].
          intro x;rewrite ScanCursorLineForward.naiveLine_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite ScanCursorLineForward.head_cons,notnew,open.
          unfold ScanCursorLineForward.bodyList;rewrite same;cbn[lift];unfold ScanCursorLineForward.finishList;rewrite drop_append by reflexivity;rewrite remaining;cbn[app];rewrite ScanCursorLineForward.tail_cons,notnew2;reflexivity.
     * right;exists tag,r;split.
       -- eapply suffix_trans;[exact suffix|eapply suffix_trans;[apply suffix_cons|exact dropped_suffix]].
       -- intro x;rewrite ScanCursorLineForward.naiveLine_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite ScanCursorLineForward.head_cons,notnew,open.
          unfold ScanCursorLineForward.bodyList;rewrite same;reflexivity.
   + right;exists expectedObject,(c::input);split;[exact dropped_suffix|].
     intro x;rewrite ScanCursorLineForward.naiveLine_head,drop_append by reflexivity;rewrite dropped;cbn[app];rewrite ScanCursorLineForward.head_cons,notnew,open;reflexivity.
Qed.
Theorem incomplete_no_newline:forall input value rest,
 Scan.naiveLine input=ok(value,None)rest->~In 10 input.
Proof.
 intros input value rest accepted found;destruct(split_first input found)as[pre[tail[E none]]];subst input.
 destruct(line pre none)as[[other same]|[tag[suffix[outside same]]]];rewrite same in accepted;discriminate.
Qed.
End ScanCompleteLineLocal.
Print Assumptions ScanCompleteLineLocal.line.
Print Assumptions ScanCompleteLineLocal.incomplete_no_newline.
