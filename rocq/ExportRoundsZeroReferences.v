(** Actual round-zero lookups read good entries at the source-readable indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsPages ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood
 ExportRoundsEmbedding ExportRoundsSelector ExportRoundsRecordKeys ExportRoundsKeys ExportRoundsKeysRep
 ExportRoundsBuilder ExportRoundsChunkTable ExportRoundsZero ExportRoundsZeroLookup.
Import ListNotations ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood ExportRoundsEmbedding ExportRoundsSelector.
Unset Implicit Arguments.
Module ExportRoundsZeroReferences.
Definition Entries A(Sel:Sel A)P c0 recs(t:ExportRoundsBuilder.TB A)values:=forall k v,
 nth_error(ExportRoundsBuilder.data t)k=Some v->ExportRoundsChunkTable.byteN(ExportRoundsBuilder.late t)k<>1->
 GoodIn P c0 recs(nth k values 0)(inject A Sel v).
Theorem refs A default(Sel:Sel A)P c0 recs p c(t:ExportRoundsBuilder.TB A):
 ExportRoundsBuilder.Inv A t(ExportRoundsRecordKeys.idsT(wt(table A Sel))(firstn p recs))->
 Entries A Sel P c0 recs t(ExportRoundsRecordKeys.idsT(wt(table A Sel))(firstn p recs))->p<=length recs->
 forall G off,Emb G P c0 off recs->forall j v,
 ExportRoundsZero.look A default(pages A Sel P)(atTable c0(table A Sel))c(wt(table A Sel))t j=inr v->
 Good G j(inject A Sel v)/\Allowed G(off+p)(table A Sel)j.
Proof.
 intros I Entries Bound G off Embed j v Run.
 destruct Embed as[Prior[Start[Size Source]]];assert(Embed:Emb G P c0 off recs)by(repeat split;assumption).
 destruct(ExportRoundsZeroLookup.ok A default(pages A Sel P)(atTable c0(table A Sel))c(wt(table A Sel))
  (ExportRoundsBuilder.data t)(ExportRoundsBuilder.late t)(ExportRoundsBuilder.first t)(ExportRoundsBuilder.ids t)
  (ExportRoundsBuilder.bound t)j v Run)as[[Low Value]|[Nonempty[Before[k[Found[Late Key]]]]]].
 - split.
   + apply of_prior;rewrite ?Prior,?Start;assumption.
   + left;rewrite Start;exact Low.
 - pose proof(ExportRoundsBuilder.key_rep A t _ I)as[Count Shape].
   assert(Inside:k<length(ExportRoundsBuilder.data t))by(apply nth_error_Some;rewrite Found;discriminate).
   cbn[ExportRoundsBuilder.keys ExportRoundsKeys.count]in Count.
   assert(KeyValue:nth k(ExportRoundsRecordKeys.idsT(wt(table A Sel))(firstn p recs))0=j).
   { rewrite<-(ExportRoundsKeysRep.key_of(ExportRoundsBuilder.keys A t)_ k Shape ltac:(lia));exact Key. }
   split.
   + pose proof(Entries k v Found Late G off Embed)as Good;rewrite KeyValue in Good;exact Good.
   + right;rewrite(nonempty_counter G P c0 off recs p(table A Sel)(ExportRoundsBuilder.bound t)Embed Bound).
     * exact Before.
     * exact(ExportRoundsBuilder.last_counter A t _ I).
     * intro Empty;rewrite Empty in Count;cbn[length]in Count;contradiction.
Qed.
End ExportRoundsZeroReferences.
Print Assumptions ExportRoundsZeroReferences.refs.
