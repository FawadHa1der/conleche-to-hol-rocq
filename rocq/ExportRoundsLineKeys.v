(** Pending prefix counts recover the exact source line counter and bound key. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsCounterLast
 ExportRoundsRecordKeys ExportRoundsGood ExportRoundsEmbedding ExportRoundsKeys ExportRoundsKeysRep
 ExportRoundsBuilder ExportRoundsLaterLookup.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood ExportRoundsEmbedding.
Unset Implicit Arguments.
Module ExportRoundsLineKeys.
Lemma prefix table recs p:ExportRoundsRecordKeys.idsT table recs=
 ExportRoundsRecordKeys.idsT table(firstn p recs)++ExportRoundsRecordKeys.idsT table(skipn p recs).
Proof. rewrite<-ExportRoundsRecordKeys.append,firstn_skipn;reflexivity. Qed.
Lemma empty_counter recs:forall t c,ExportRoundsRecordKeys.idsT(wt t)recs=[]->atTable(stepAll c recs)t=atTable c t.
Proof.
 induction recs as[|r rs IH];intros t c Empty;[reflexivity|].
 cbn[ExportRoundsRecordKeys.idsT]in Empty;change(match idAt t r with Some id=>id::ExportRoundsRecordKeys.idsT(wt t)rs|None=>ExportRoundsRecordKeys.idsT(wt t)rs end=[])in Empty.
 destruct(idAt t r)eqn:Id;[discriminate|];cbn[stepAll];rewrite IH by exact Empty;rewrite step_at,Id;reflexivity.
Qed.
Theorem counter A(t:ExportRoundsBuilder.TB A)P c0 recs tb G off lo p:
 ExportRoundsBuilder.Inv A t(ExportRoundsRecordKeys.idsT(wt tb)recs)->Emb G P c0 off recs->
 lo=atTable(ctr G off)tb->p<=length recs->
 ExportRoundsLaterLookup.ctrOf lo(ExportRoundsBuilder.keys A t)(length(ExportRoundsRecordKeys.idsT(wt tb)(firstn p recs)))=
 atTable(ctr G(off+p))tb.
Proof.
 intros I Embed Lo Bound;rewrite(ExportRoundsEmbedding.counter G P c0 off recs p Embed Bound).
 pose proof(prefix(wt tb)recs p)as Prefix.
 pose proof(ExportRoundsBuilder.key_rep A t _ I)as[Count Shape].
 unfold ExportRoundsLaterLookup.ctrOf.
 destruct(ExportRoundsRecordKeys.idsT(wt tb)(firstn p recs))as[|v vs]eqn:Before.
 - cbn[length Nat.eqb];rewrite empty_counter by exact Before;exact Lo.
 - change(ExportRoundsKeys.keyOf(ExportRoundsBuilder.keys A t)(length(v::vs)-1)+1=atTable(stepAll(ctr G off)(firstn p recs))tb).
   assert(Inside:length(v::vs)-1<length(ExportRoundsRecordKeys.idsT(wt tb)recs))by(rewrite Prefix,length_app;cbn[length];lia).
   rewrite(ExportRoundsKeysRep.key_of(ExportRoundsBuilder.keys A t)_ (length(v::vs)-1)Shape Inside).
   rewrite Prefix,app_nth1 by(cbn[length];lia).
   pose proof(ExportRoundsCounterLast.counter(firstn p recs)(ctr G off)tb)as Last.
   rewrite Before in Last;destruct Last as[Impossible|Last];[discriminate|];cbn[length]in Last|-*;lia.
Qed.
Lemma suffix p:forall(recs:list LineRec)r,nth_error recs p=Some r->skipn p recs=r::skipn(S p)recs.
Proof. induction p;intros[|x xs]r Found;cbn[nth_error skipn]in *;try discriminate;[inversion Found;reflexivity|apply IHp;exact Found]. Qed.
Theorem key_line A(t:ExportRoundsBuilder.TB A)recs tb p r id:
 ExportRoundsBuilder.Inv A t(ExportRoundsRecordKeys.idsT(wt tb)recs)->
 nth_error recs p=Some r->idAt tb r=Some id->
 length(ExportRoundsRecordKeys.idsT(wt tb)(firstn p recs))<length(ExportRoundsBuilder.data t)/\
 ExportRoundsKeys.keyOf(ExportRoundsBuilder.keys A t)(length(ExportRoundsRecordKeys.idsT(wt tb)(firstn p recs)))=id.
Proof.
 intros I Found Id;pose proof(ExportRoundsBuilder.key_rep A t _ I)as[Count Shape].
 cbn[ExportRoundsBuilder.keys ExportRoundsKeys.count]in Count.
 pose proof(prefix(wt tb)recs p)as Prefix;rewrite(suffix p recs r Found)in Prefix.
 cbn[ExportRoundsRecordKeys.idsT]in Prefix;change(ExportRoundsRecordKeys.idsT(wt tb)recs=
 ExportRoundsRecordKeys.idsT(wt tb)(firstn p recs)++match idAt tb r with Some i=>i::ExportRoundsRecordKeys.idsT(wt tb)(skipn(S p)recs)|None=>ExportRoundsRecordKeys.idsT(wt tb)(skipn(S p)recs)end)in Prefix.
 rewrite Id in Prefix;assert(Inside:length(ExportRoundsRecordKeys.idsT(wt tb)(firstn p recs))<length(ExportRoundsRecordKeys.idsT(wt tb)recs))by(rewrite Prefix,length_app;cbn[length];lia).
 split;[lia|rewrite(ExportRoundsKeysRep.key_of(ExportRoundsBuilder.keys A t)_ _ Shape Inside),Prefix,nth_middle;reflexivity].
Qed.
End ExportRoundsLineKeys.
Print Assumptions ExportRoundsLineKeys.counter.
Print Assumptions ExportRoundsLineKeys.key_line.
