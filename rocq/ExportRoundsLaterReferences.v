(** Later-round lookup success derives source Good and the original line bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsChunkTable ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood ExportRoundsEmbedding
 ExportRoundsSelector ExportRoundsRecordKeys ExportRoundsKeys ExportRoundsBuilder ExportRoundsSegment
 ExportRoundsZeroReferences ExportRoundsLaterLookup ExportRoundsLineKeys ExportRoundsLate.
Import ListNotations ExportRoundsCounterOrder ExportRoundsGood ExportRoundsEmbedding ExportRoundsSelector.
Unset Implicit Arguments.
Module ExportRoundsLaterReferences.
Theorem refs A(Sel:Sel A)P c0 recs(t:ExportRoundsBuilder.TB A)seg c G off p lo lv ld:
 ExportRoundsBuilder.Inv A t(ExportRoundsRecordKeys.idsT(wt(table A Sel))recs)->
 ExportRoundsZeroReferences.Entries A Sel P c0 recs t(ExportRoundsRecordKeys.idsT(wt(table A Sel))recs)->
 Emb G P c0 off recs->lo=atTable(ctr G off)(table A Sel)->p<=length recs->
 ExportRoundsLate.LateOK A G(inject A Sel)t lv ld->
 (forall e k w,e<c->ExportRoundsSegment.getAt A seg e k=Some w->
   exists K',nth_error(ExportRoundsSegment.keys seg)e=Some K'/\Good G(ExportRoundsKeys.keyOf K' k)(inject A Sel w))->
 forall j v,ExportRoundsLaterLookup.rLk A(pages A Sel P)seg(atTable c0(table A Sel))c lo(ExportRoundsBuilder.keys A t)
 (ExportRoundsBuilder.data t)(ExportRoundsBuilder.late t)(ExportRoundsBuilder.slots t)lv ld(wt(table A Sel))
 (ExportRoundsLaterLookup.ctrOf lo(ExportRoundsBuilder.keys A t)(length(ExportRoundsRecordKeys.idsT(wt(table A Sel))(firstn p recs))))j=inr v->
 Good G j(inject A Sel v)/\Allowed G(off+p)(table A Sel)j.
Proof.
 intros I Entries Embed Lo Bound Late Earlier j v Run.
 assert(Prior:forall j w,j<atTable c0(table A Sel)->ExportRoundsPages.get A(pages A Sel P)j=Some w->Good G j(inject A Sel w)).
 {intros i w Low Found;destruct Embed as[Pri[Start Rest]];apply of_prior;rewrite ?Pri,?Start;assumption. }
 assert(Own:forall k w,ExportRoundsChunkTable.slotGet A(ExportRoundsBuilder.data t)(ExportRoundsBuilder.late t)(ExportRoundsBuilder.slots t)lv ld k=Some w->Good G(ExportRoundsKeys.keyOf(ExportRoundsBuilder.keys A t)k)(inject A Sel w)).
 {intros k w Found;eapply ExportRoundsLate.get_good;eassumption. }
 destruct(ExportRoundsLaterLookup.good A(fun j w=>Good G j(inject A Sel w))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Own Earlier Run)as[Good Before].
 split;[exact Good|right];rewrite(ExportRoundsLineKeys.counter A t P c0 recs(table A Sel)G off lo p I Embed Lo Bound)in Before;exact Before.
Qed.
End ExportRoundsLaterReferences.
Print Assumptions ExportRoundsLaterReferences.refs.
