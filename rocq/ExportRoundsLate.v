(** The source LateOK invariant and exact deferred-slot writes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsTagged ExportRoundsGood ExportRoundsEmbedding ExportRoundsSelector
 ExportRoundsKeys ExportRoundsKeysRep ExportRoundsBuilder ExportRoundsBuilderShape ExportRoundsChunkTable
 ExportRoundsZeroReferences ExportRoundsSet.
Import ListNotations ExportRoundsTagged ExportRoundsGood ExportRoundsEmbedding ExportRoundsSelector ExportRoundsBuilder.
Unset Implicit Arguments.
Module ExportRoundsLate.
Definition LateOK A G(inj:A->TV)(t:TB A)(lv:list A)(ld:list nat):=
 length lv=pending t/\length ld=pending t/\forall k v,k<length(data t)->
 ExportRoundsChunkTable.byteN(late t)k=1->ExportRoundsChunkTable.byteN ld(nth k(slots t)0)=1->
 nth_error lv(nth k(slots t)0)=Some v->Good G(ExportRoundsKeys.keyOf(keys A t)k)(inj v).
Lemma zero n k:ExportRoundsChunkTable.byteN(repeat 0 n)k=0.
Proof. unfold ExportRoundsChunkTable.byteN;revert k;induction n;intros[|k];cbn[repeat nth];auto. Qed.
Theorem initial A G inj(t:TB A)default:LateOK A G inj t(repeat default(pending t))(repeat 0(pending t)).
Proof. split;[apply repeat_length|split;[apply repeat_length|]];intros k v Inside Late Done Value;rewrite zero in Done;discriminate. Qed.
Theorem get_good A(Sel:Sel A)P c0 recs t ids G off lv ld k v:
 Inv A t ids->ExportRoundsZeroReferences.Entries A Sel P c0 recs t ids->Emb G P c0 off recs->
 LateOK A G(inject A Sel)t lv ld->
 ExportRoundsChunkTable.slotGet A(data t)(late t)(slots t)lv ld k=Some v->
 Good G(ExportRoundsKeys.keyOf(keys A t)k)(inject A Sel v).
Proof.
 intros I Entries Embed[Lv[Ld LateGood]];unfold ExportRoundsChunkTable.slotGet.
 destruct(nth_error(data t)k)as[w|]eqn:Value;[|discriminate].
 assert(Inside:k<length(data t))by(apply nth_error_Some;rewrite Value;discriminate).
 destruct(ExportRoundsChunkTable.byteN(late t)k=?1)eqn:Late.
 - apply Nat.eqb_eq in Late;unfold ExportRoundsChunkTable.lateVal.
   destruct(ExportRoundsChunkTable.byteN ld(nth k(slots t)0)=?1)eqn:Done;[|discriminate];apply Nat.eqb_eq in Done.
   intro Found;eapply LateGood;eassumption.
 - apply Nat.eqb_neq in Late;intro Found;inversion Found;subst w.
   pose proof(key_rep A t ids I)as[Count Shape];cbn[keys ExportRoundsKeys.count]in Count.
   rewrite(ExportRoundsKeysRep.key_of(keys A t)ids k Shape ltac:(lia));eapply Entries;eassumption.
Qed.
Theorem write A G inj(t:TB A)lv ld k0 v:
 ExportRoundsBuilderShape.Unique A t->LateOK A G inj t lv ld->
 k0<length(data t)->ExportRoundsChunkTable.byteN(late t)k0=1->
 Good G(ExportRoundsKeys.keyOf(keys A t)k0)(inj v)->
 LateOK A G inj t(ExportRoundsSet.set A lv(nth k0(slots t)0)v)(ExportRoundsSet.set nat ld(nth k0(slots t)0)1).
Proof.
 intros Unique[Lv[Ld Old]]Inside Late New;split;[rewrite ExportRoundsSet.size;exact Lv|split;[rewrite ExportRoundsSet.size;exact Ld|]].
 intros k w Bound IsLate Done Value;rewrite ExportRoundsSet.byte_set in Done;rewrite ExportRoundsSet.lookup in Value.
 destruct(Nat.eq_dec(nth k(slots t)0)(nth k0(slots t)0))as[Same|Different].
 - assert(k=k0)by(eapply Unique;eassumption);subst k;rewrite Nat.eqb_refl in Value.
   destruct(nth k0(slots t)0<?length lv);[inversion Value;subst w;exact New|discriminate].
 - assert(Other:(nth k(slots t)0=?nth k0(slots t)0)=false)by(apply Nat.eqb_neq;exact Different).
   rewrite Other in Done,Value;cbn[andb]in Done;eapply Old;eassumption.
Qed.
End ExportRoundsLate.
Print Assumptions ExportRoundsLate.get_good.
Print Assumptions ExportRoundsLate.write.
