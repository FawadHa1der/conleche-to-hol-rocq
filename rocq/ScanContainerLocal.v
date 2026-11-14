(** Newline locality of guarded source container loops. The shared loop theorem
    preserves progress failures as well as successful and ordinary-error suffixes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanLineLocal ScanScalarLocal ScanStringLocal.
Import ListNotations ScanTypes ScanLineLocal.
Unset Implicit Arguments.
Module ScanContainerLocal.
Theorem list_step:forall A start(item:Bytes->NRes A),start 10=false->Holds item->
 forall l st,~In 10 l->StepAt(Scan.listStep start item)l st.
Proof.
 intros A start item stop local l[acc want]none;destruct l as[|c l].
 - exists(Scan.Finished(err expectedList[]));split;[apply suffix_refl|intro x;cbn[app Scan.listStep Scan.isWs];rewrite stop;reflexivity].
 - destruct(Scan.isWs c)eqn:ws.
   + exists(Scan.Continue l(acc,want));split;[apply suffix_cons|intro x;cbn[app Scan.listStep];rewrite ws;reflexivity].
   + destruct(c=?93)eqn:close.
     * destruct(want&&negb(List.length acc=?0))eqn:trailing.
       -- exists(Scan.Finished(err expectedList(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.listStep];rewrite ws,close,trailing;reflexivity].
       -- exists(Scan.Finished(ok(rev acc)l));split;[apply suffix_cons|intro x;cbn[app Scan.listStep];rewrite ws,close,trailing;reflexivity].
     * destruct(c=?44)eqn:comma.
       -- destruct want.
          ++ exists(Scan.Finished(err expectedList(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.listStep];rewrite ws,close,comma;reflexivity].
          ++ exists(Scan.Continue l(acc,true));split;[apply suffix_cons|intro x;cbn[app Scan.listStep];rewrite ws,close,comma;reflexivity].
       -- destruct(start c)eqn:begin.
          ++ destruct want.
             ** destruct(local(c::l)none)as[[value rest|tag rest][suffix same]];cbn[app] in same.
                --- exists(Scan.Continue rest(value::acc,false));split;[exact suffix|intro x;cbn[app Scan.listStep];rewrite ws,close,comma,begin;rewrite same;reflexivity].
                --- exists(Scan.Finished(err tag rest));split;[exact suffix|intro x;cbn[app Scan.listStep];rewrite ws,close,comma,begin;rewrite same;reflexivity].
             ** exists(Scan.Finished(err expectedList(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.listStep];rewrite ws,close,comma,begin;reflexivity].
          ++ exists(Scan.Finished(err expectedList(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.listStep];rewrite ws,close,comma,begin;reflexivity].
Qed.
Lemma list_cons:forall A start(item:Bytes->NRes A)c rest,
 Scan.naiveList start item(c::rest)=if c=?91 then Scan.run(Scan.listStep start item)rest([],true)else err expectedList(c::rest).
Proof. intros A start item c rest;do 91(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem list:forall A start(item:Bytes->NRes A),start 10=false->Holds item->Holds(Scan.naiveList start item).
Proof.
 intros A start item stop local l none;destruct l as[|c l].
 - exists(err expectedList[]);split;[apply suffix_refl|reflexivity].
 - destruct(c=?91)eqn:open.
   + destruct(loop _ _(Scan.listStep start item)(list_step A start item stop local)([],true)l(no_newline_tail c l none))as[result[suffix same]].
     exists result;split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app];rewrite list_cons,open;apply same].
   + exists(err expectedList(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite list_cons,open;reflexivity].
Qed.
Theorem nat_list:Holds Scan.naiveNatList.
Proof. apply list;[reflexivity|apply ScanScalarLocal.natural]. Qed.
Theorem braced_step:forall l depth,~In 10 l->StepAt Scan.skipBracedStep l depth.
Proof.
 intros l depth none;destruct l as[|c l].
 - exists(Scan.Finished(err expectedObject[]));split;[apply suffix_refl|reflexivity].
 - destruct(c=?34)eqn:quote.
   + destruct(ScanStringLocal.body l)as[failed|[body[rest[suffix same]]]].
     * exists(Scan.Finished(err expectedObject(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.skipBracedStep];rewrite quote,failed;reflexivity].
     * exists(Scan.Continue rest depth);split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app Scan.skipBracedStep];rewrite quote,same;reflexivity].
   + destruct(c=?10)eqn:newline.
     * exists(Scan.Finished(err expectedObject(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.skipBracedStep];rewrite quote,newline;reflexivity].
     * destruct((c=?123)||(c=?91))eqn:open.
       -- exists(Scan.Continue l(S depth));split;[apply suffix_cons|intro x;cbn[app Scan.skipBracedStep];rewrite quote,newline,open;reflexivity].
       -- destruct((c=?125)||(c=?93))eqn:close.
          ++ destruct depth as[|depth].
             ** exists(Scan.Finished(ok tt l));split;[apply suffix_cons|intro x;cbn[app Scan.skipBracedStep];rewrite quote,newline,open,close;reflexivity].
             ** exists(Scan.Continue l depth);split;[apply suffix_cons|intro x;cbn[app Scan.skipBracedStep];rewrite quote,newline,open,close;reflexivity].
          ++ exists(Scan.Continue l depth);split;[apply suffix_cons|intro x;cbn[app Scan.skipBracedStep];rewrite quote,newline,open,close;reflexivity].
Qed.
Theorem braced:forall depth,Holds(fun l=>Scan.run Scan.skipBracedStep l depth).
Proof. apply loop;exact braced_step. Qed.
Theorem object_step:forall State(fields:Key->option(Scan.Slot State))required,
 (forall key slot,fields key=Some slot->forall value,Holds(fun l=>Scan.slotRead slot l value))->
 forall l st,~In 10 l->StepAt(Scan.objectStep fields required)l st.
Proof.
 intros State fields required local l[want seen value]none;destruct l as[|c l].
 - exists(Scan.Finished(err expectedComma[]));split;[apply suffix_refl|reflexivity].
 - destruct(Scan.isWs c)eqn:ws.
   + exists(Scan.Continue l(Scan.mkObjState want seen value));split;[apply suffix_cons|intro x;cbn[app Scan.objectStep];rewrite ws;reflexivity].
   + destruct(c=?125)eqn:close.
     * destruct(want&&negb(seen=?0))eqn:trailing.
       -- exists(Scan.Finished(err expectedKey(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,trailing;reflexivity].
       -- destruct(negb(Nat.land seen required=?required))eqn:missing.
          ++ exists(Scan.Finished(err missingKey(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,trailing,missing;reflexivity].
          ++ exists(Scan.Finished(ok value l));split;[apply suffix_cons|intro x;cbn[app Scan.objectStep];rewrite ws,close,trailing,missing;reflexivity].
     * destruct(c=?44)eqn:comma.
       -- destruct want.
          ++ exists(Scan.Finished(err expectedKey(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,comma;reflexivity].
          ++ exists(Scan.Continue l(Scan.mkObjState true seen value));split;[apply suffix_cons|intro x;cbn[app Scan.objectStep];rewrite ws,close,comma;reflexivity].
       -- destruct(c=?34)eqn:quote.
          2:{exists(Scan.Finished(err expectedComma(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,comma,quote;reflexivity]. }
          destruct want.
          2:{exists(Scan.Finished(err expectedComma(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,comma,quote;reflexivity]. }
          destruct(ScanScalarLocal.key l)as[failed|[key[r1[suffix1 readkey]]]].
          1:{exists(Scan.Finished(err expectedKey(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,comma,quote,failed;reflexivity]. }
          destruct(ScanScalarLocal.value r1)as[failed|[lv[suffix2 readvalue]]].
          1:{exists(Scan.Finished(err expectedColon(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,comma,quote,readkey,failed;reflexivity]. }
          destruct(fields(Scan.keyOf key))as[slot|]eqn:select.
          2:{exists(Scan.Finished(err unknownKey(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,comma,quote,readkey,readvalue,select;reflexivity]. }
          destruct(negb(Nat.land seen(Scan.slotMask slot)=?0))eqn:duplicate.
          1:{exists(Scan.Finished(err duplicateKey(c::l)));split;[apply suffix_refl|intro x;cbn[app Scan.objectStep];rewrite ws,close,comma,quote,readkey,readvalue,select,duplicate;reflexivity]. }
          assert(value_suffix:Suffix lv(c::l))by(eapply suffix_trans;[exact suffix2|eapply suffix_trans;[exact suffix1|apply suffix_cons]]).
          destruct(local _ _ select value lv(suffix_no_newline lv(c::l)value_suffix none))as[[next rest|tag rest][suffix3 readslot]].
          ++ exists(Scan.Continue rest(Scan.mkObjState false(Nat.lor seen(Scan.slotMask slot))next));split.
             ** eapply suffix_trans;[exact suffix3|exact value_suffix].
             ** intro x;cbn[app Scan.objectStep];rewrite ws,close,comma,quote,readkey,readvalue,select,duplicate,readslot;reflexivity.
          ++ exists(Scan.Finished(err tag rest));split.
             ** eapply suffix_trans;[exact suffix3|exact value_suffix].
             ** intro x;cbn[app Scan.objectStep];rewrite ws,close,comma,quote,readkey,readvalue,select,duplicate,readslot;reflexivity.
Qed.
Lemma object_cons:forall State A fields required(initial:State)(finish:State->A)c rest,
 Scan.naiveObject fields required initial finish(c::rest)=if c=?123 then
 resultMap finish(Scan.run(Scan.objectStep fields required)rest(Scan.mkObjState true 0 initial))else err expectedObject(c::rest).
Proof. intros State A fields required initial finish c rest;do 123(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem object:forall State A(fields:Key->option(Scan.Slot State))required(initial:State)(finish:State->A),
 (forall key slot,fields key=Some slot->forall value,Holds(fun l=>Scan.slotRead slot l value))->
 Holds(Scan.naiveObject fields required initial finish).
Proof.
 intros State A fields required initial finish local l none;destruct l as[|c l].
 - exists(err expectedObject[]);split;[apply suffix_refl|reflexivity].
 - destruct(c=?123)eqn:open.
   + pose proof(loop _ _(Scan.objectStep fields required)(object_step State fields required local)(Scan.mkObjState true 0 initial))as looping.
     destruct(mapped _ _ _ finish looping l(no_newline_tail c l none))as[result[suffix same]].
     exists result;split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|intro x;cbn[app];rewrite object_cons,open;apply same].
   + exists(err expectedObject(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite object_cons,open;reflexivity].
Qed.
Theorem slot:forall State A mask(scan:Bytes->NRes A)(put:A->State->State),
 Holds scan->forall value,Holds(fun l=>Scan.slotRead(Scan.slotOf mask scan put)l value).
Proof. intros State A mask scan put local value;apply mapped;exact local. Qed.
End ScanContainerLocal.
Print Assumptions ScanContainerLocal.list.
Print Assumptions ScanContainerLocal.braced.
Print Assumptions ScanContainerLocal.object.
