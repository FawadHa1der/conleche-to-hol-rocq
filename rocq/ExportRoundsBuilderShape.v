(** The first source key and injective deferred-slot numbering. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysRep ExportRoundsChunkTable ExportRoundsBuilder.
Import ListNotations ExportRoundsBuilder.
Unset Implicit Arguments.
Module ExportRoundsBuilderShape.
Definition Head A(t:TB A)values:=forall i,nth_error values 0=Some i->first t=i.
Definition Unique A(t:TB A):=forall k k',k<length(data t)->k'<length(data t)->
 ExportRoundsChunkTable.byteN(late t)k=1->ExportRoundsChunkTable.byteN(late t)k'=1->
 nth k(slots t)0=nth k'(slots t)0->k=k'.
Theorem blank_head A:Head A(blank A)[].
Proof. intros i Found;discriminate. Qed.
Theorem blank_unique A:Unique A(blank A).
Proof. intros k k' Bound;cbn[blank data length]in Bound;lia. Qed.
Theorem push_head A(t:TB A)values id value waiting:Inv A t values->Head A t values->
 Head A(push A t id value waiting)(values++[id]).
Proof.
 intros I H key Found;pose proof(key_rep A t values I)as[Count Shape].
 cbn[keys ExportRoundsKeys.count]in Count;cbn[push first];rewrite Count.
 destruct values as[|x xs];cbn[length app nth_error]in Found|-*.
 - inversion Found;reflexivity.
 - inversion Found;subst key;apply H;reflexivity.
Qed.
Theorem push_unique A(t:TB A)values id value waiting:Inv A t values->Unique A t->
 Unique A(push A t id value waiting).
Proof.
 intros I Unique k k' Bound Bound' Late Late' Equal.
 destruct I as[Rep Strict Last LateLength SlotLength Slots].
 cbn[push data]in Bound,Bound';rewrite length_app in Bound,Bound';cbn[length]in Bound,Bound'.
 cbn[push late]in Late,Late';unfold ExportRoundsChunkTable.byteN in Late,Late'.
 cbn[push slots]in Equal.
 destruct(Nat.lt_ge_cases k(length(data t))), (Nat.lt_ge_cases k'(length(data t))).
 - rewrite app_nth1 in Late,Late',Equal by lia;rewrite app_nth1 in Equal by lia.
   exact(Unique k k' H H0 Late Late' Equal).
 - assert(k'=length(data t))by lia;subst k';rewrite app_nth1 in Late by lia.
   rewrite<-LateLength,nth_middle in Late';rewrite app_nth1 in Equal by lia.
   rewrite<-SlotLength,nth_middle in Equal;destruct waiting;[|discriminate].
   pose proof(Slots k H Late);lia.
 - assert(k=length(data t))by lia;subst k;rewrite app_nth1 in Late' by lia.
   rewrite<-LateLength,nth_middle in Late;rewrite app_nth2 in Equal by lia.
   replace(length(data t)-length(slots t))with 0 in Equal by lia;cbn[nth]in Equal.
   rewrite app_nth1 in Equal by lia;destruct waiting;[|discriminate].
   pose proof(Slots k' H0 Late');lia.
 - lia.
Qed.
End ExportRoundsBuilderShape.
Print Assumptions ExportRoundsBuilderShape.push_unique.
