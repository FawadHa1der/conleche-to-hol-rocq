(** Deferred base lookups against actual slot promises. The outer None
    means that evaluation is blocked on an unresolved promise; Some None
    is a completed missing-name/entry answer. Visibility and base lookup
    are tested before demanding a slot, as in the source FBase. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourcePromiseProtocol SourcePromiseSlots
 SourcePromiseArrayHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeferredPromiseLookup.
Module D:=SourceDeferredBase.
Module P:=SourcePromiseProtocol.
Module A:=SourcePromiseArrayHistory.
Definition Slot:=(list ConstantInfo*list ProjTable)%type.
Definition empty:Slot:=([],[]).
Definition slot(states:list(P.State Slot))key:option(option Slot):=
 match nth_error states key with
 |None=>Some None
 |Some state=>option_map(@Some Slot)(SourcePromiseSlots.read Slot empty state)
 end.
Definition constant hash base states below name:option(option ConstantInfo):=
 match D.baseGet hash base name with
 |None=>Some None
 |Some(c,(key,index))=>if c<?below then
   option_map(fun answer=>match answer with Some(cs,_)=>nth_error cs index|None=>None end)(slot states key)
   else Some None
 end.
Definition table hash base states below name:option(option ProjTable):=
 match D.baseGet hash base name with
 |None=>Some None
 |Some(c,(key,_))=>if c<?below then
   option_map(fun answer=>match answer with Some(_,tables)=>D.lastTable name tables|None=>None end)(slot states key)
   else Some None
 end.
Definition Agrees states(slots:D.Slots):=length slots=length states /\
 forall key value,A.Read Slot empty states key value->nth_error slots key=Some value.
Theorem slot_sound states slots key answer:Agrees states slots->slot states key=Some answer->nth_error slots key=answer.
Proof.
 intros[Size Values];unfold slot;destruct(nth_error states key)as[state|]eqn:At.
 - destruct(SourcePromiseSlots.read Slot empty state)as[value|]eqn:Read;[|discriminate].
   intro Result;injection Result as Equal;subst answer;apply Values;exists state;split;assumption.
 - intro Result;injection Result as Equal;subst answer.
   apply(proj2(nth_error_None slots key));rewrite Size.
   exact(proj1(nth_error_None states key)At).
Qed.
Theorem constant_sound hash base states slots below name answer:Agrees states slots->
 constant hash base states below name=Some answer->D.find hash base slots below name=answer.
Proof.
 intros Agreement;unfold constant,D.find;destruct(D.baseGet hash base name)as[[c[key index]]|];[|intro Equal;injection Equal;auto].
 destruct(c<?below);[|intro Equal;injection Equal;auto].
 destruct(slot states key)as[value|]eqn:Read;[|discriminate].
 intro Equal;injection Equal as Answer;subst answer;unfold D.slotGet.
 rewrite(slot_sound states slots key value Agreement Read);destruct value as[[cs tables]|];reflexivity.
Qed.
Theorem table_sound hash base states slots below name answer:Agrees states slots->
 table hash base states below name=Some answer->D.findTable hash base slots below name=answer.
Proof.
 intros Agreement;unfold table,D.findTable;destruct(D.baseGet hash base name)as[[c[key index]]|];[|intro Equal;injection Equal;auto].
 destruct(c<?below);[|intro Equal;injection Equal;auto].
 destruct(slot states key)as[value|]eqn:Read;[|discriminate].
 intro Equal;injection Equal as Answer;subst answer;unfold D.slotTables.
 rewrite(slot_sound states slots key value Agreement Read);destruct value as[[cs tables]|];reflexivity.
Qed.
Theorem slot_blocked states key:slot states key=None<->exists state,
 nth_error states key=Some state /\ P.stored Slot state=None.
Proof.
 unfold slot;destruct(nth_error states key)as[state|]eqn:At.
 - unfold SourcePromiseSlots.read;destruct(P.stored Slot state)as[[value|]|]eqn:Stored;cbn[option_map];split;intro H;try discriminate.
   + destruct H as[other[Equal Empty]];injection Equal as Same;subst other;congruence.
   + destruct H as[other[Equal Empty]];injection Equal as Same;subst other;congruence.
   + exists state;split;[reflexivity|exact Stored].
   + reflexivity.
 - split;intro H;[discriminate|destruct H as[state[Impossible Empty]];discriminate].
Qed.
Theorem constant_blocked hash base states below name:constant hash base states below name=None<->
 exists c key index,D.baseGet hash base name=Some(c,(key,index)) /\ c<below /\ slot states key=None.
Proof.
 unfold constant;destruct(D.baseGet hash base name)as[[c[key index]]|]eqn:Base.
 - destruct(c<?below)eqn:Visible.
   + split.
     * intro Blocked;exists c,key,index;split;[reflexivity|split;[apply Nat.ltb_lt;exact Visible|]].
       destruct(slot states key);[discriminate|reflexivity].
     * intros[c'[key'[index'[Same[Inside Blocked]]]]];injection Same as C Key Index;subst c' key' index';rewrite Blocked;reflexivity.
   + split;[discriminate|intros[c'[key'[index'[Same[Inside Blocked]]]]];injection Same as C Key Index;subst c' key' index';apply Nat.ltb_ge in Visible;exfalso;exact(Nat.lt_irrefl c(Nat.lt_le_trans _ _ _ Inside Visible))].
 - split;[discriminate|intros[c[key[index[Impossible Rest]]]];discriminate].
Qed.
End SourceDeferredPromiseLookup.
Print Assumptions SourceDeferredPromiseLookup.constant_sound.
Print Assumptions SourceDeferredPromiseLookup.table_sound.
Print Assumptions SourceDeferredPromiseLookup.constant_blocked.
