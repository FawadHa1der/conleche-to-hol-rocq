(** Round-zero table storage and the exact successful/deferred append updates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysRep ExportRoundsKeysFind
 ExportRoundsKeysPush ExportRoundsChunkTable.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsBuilder.
Record TB(A:Type):=mkTB{data:list A;late:list nat;slots:list nat;pending:nat;first:nat;ids:list nat;bound:nat}.
Arguments data{A}_ . Arguments late{A}_ . Arguments slots{A}_ . Arguments pending{A}_ .
Arguments first{A}_ . Arguments ids{A}_ . Arguments bound{A}_ .
Definition keys A(t:TB A):=ExportRoundsKeys.mkKeys(first t)(length(data t))(ids t).
Definition blank A:=mkTB A[][][]0 0[]0.
Definition tab A(default:A)(t:TB A):=ExportRoundsChunkTable.mkCTab A(data t)(late t)(slots t)
 (repeat default(pending t))(repeat 0(pending t)).
Definition push A(t:TB A)id value(waiting:bool):=mkTB A(data t++[value])
 (late t++[if waiting then 1 else 0])(slots t++[if waiting then pending t else 0])
 (if waiting then S(pending t)else pending t)
 (if length(data t)=?0 then id else first t)
 (ExportRoundsKeysPush.keysPush(length(data t))(first t)(bound t)(ids t)id)(S id).
Definition Fits A(t:TB A)id:=length(data t)=0\/bound t<=id.
Record Inv A(t:TB A)values:Prop:=mkInv{
 key_rep:ExportRoundsKeysRep.Rep(keys A t)values;
 increasing:ExportRoundsKeysFind.Strict values;
 last_counter:ExportRoundsKeysPush.LastCounter values(bound t);
 late_length:length(late t)=length(data t);
 slots_length:length(slots t)=length(data t);
 late_slot:forall k,k<length(data t)->ExportRoundsChunkTable.byteN(late t)k=1->nth k(slots t)0<pending t}.
Theorem blank_inv A:Inv A(blank A)[].
Proof.
 constructor;cbn[blank data late slots keys first ids bound pending].
 - split;[reflexivity|left;split;[reflexivity|intros;cbn in *;lia]].
 - intros a b Before Bound;cbn in Bound;lia.
 - left;reflexivity.
 - reflexivity.
 - reflexivity.
 - intros k Bound;cbn in Bound;lia.
Qed.
Theorem push_keys A(t:TB A)id value waiting:
 keys A(push A t id value waiting)=ExportRoundsKeysPush.pushed(keys A t)(bound t)id.
Proof.
 unfold keys,push,ExportRoundsKeysPush.pushed;cbn[first data ids ExportRoundsKeys.count ExportRoundsKeys.first ExportRoundsKeys.ids].
 rewrite length_app;cbn[length];f_equal;lia.
Qed.
Theorem push_inv A(t:TB A)values id value waiting:Inv A t values->Fits A t id->
 Inv A(push A t id value waiting)(values++[id]).
Proof.
 intros I Fit;destruct I as[Rep Strict Last LateLength SlotLength Slots];constructor.
 - rewrite push_keys;apply ExportRoundsKeysPush.rep;assumption.
 - apply ExportRoundsKeysPush.strict_push with(bound:=bound t);[exact Strict|exact Last|].
   destruct Fit as[Empty|Fit];[left|right;exact Fit].
   apply length_zero_iff_nil;destruct Rep as[Count Shape];cbn[keys ExportRoundsKeys.count]in Count;lia.
 - cbn[push bound];apply ExportRoundsKeysPush.last_push.
 - cbn[push late data];rewrite !length_app;cbn[length];lia.
 - cbn[push slots data];rewrite !length_app;cbn[length];lia.
 - intros k Inside Mark;cbn[push data]in Inside;rewrite length_app in Inside;cbn[length]in Inside.
   cbn[push late]in Mark;unfold ExportRoundsChunkTable.byteN in Mark.
   cbn[push slots pending];destruct(Nat.lt_ge_cases k(length(data t))).
   + rewrite app_nth1 in Mark by lia;rewrite app_nth1 by lia.
     specialize(Slots k H Mark);destruct waiting;lia.
   + assert(k=length(data t))by lia;subst k;rewrite<-LateLength in Mark;rewrite nth_middle in Mark.
     rewrite<-SlotLength,nth_middle;destruct waiting;[lia|discriminate].
Qed.
Theorem tab_slots A default(t:TB A)values:Inv A t values->ExportRoundsChunkTable.SlotsOK A(tab A default t).
Proof.
 intro I;destruct I as[Rep Strict Last LateLength SlotLength Slots].
 intros k Inside Mark;cbn[tab ExportRoundsChunkTable.initial ExportRoundsChunkTable.late ExportRoundsChunkTable.slots ExportRoundsChunkTable.values]in *.
 rewrite repeat_length;apply Slots;assumption.
Qed.
End ExportRoundsBuilder.
Print Assumptions ExportRoundsBuilder.push_inv.
Print Assumptions ExportRoundsBuilder.tab_slots.
