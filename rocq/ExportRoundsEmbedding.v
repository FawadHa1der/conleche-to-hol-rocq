(** The exact source embedding of one owner chunk into a window. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsCounterLast
 ExportRoundsRecordKeys ExportRoundsKeysPush ExportRoundsGood.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood.
Unset Implicit Arguments.
Module ExportRoundsEmbedding.
Definition Emb G P c0 off recs:=prior G=P/\start G=c0/\off+length recs<=length(records G)/\
 forall q r,nth_error recs q=Some r->nth_error(records G)(off+q)=Some r.
Definition GoodIn P c0 recs j v:=forall G off,Emb G P c0 off recs->Good G j v.
Lemma firstn_add A off:forall p(records:list A),
 firstn(off+p)records=firstn off records++firstn p(skipn off records).
Proof.
 induction off as[|off IH];intros p[|x xs];cbn[firstn skipn app Nat.add];try rewrite firstn_nil;try reflexivity.
 f_equal;apply IH.
Qed.
Theorem local_prefix G P c0 off recs p:Emb G P c0 off recs->p<=length recs->
 firstn p(skipn off(records G))=firstn p recs.
Proof.
 intros[_[_[Bound Entries]]]Within;apply nth_error_ext;intro i;rewrite !nth_error_firstn.
 destruct(i<?p)eqn:Inside;[|reflexivity];apply Nat.ltb_lt in Inside;rewrite nth_error_skipn.
 destruct(nth_error recs i)eqn:Record.
 - apply Entries;exact Record.
 - apply nth_error_None in Record;lia.
Qed.
Theorem take G P c0 off recs p:Emb G P c0 off recs->p<=length recs->
 firstn(off+p)(records G)=firstn off(records G)++firstn p recs.
Proof. intros H Bound;rewrite firstn_add,(local_prefix G P c0 off recs p H Bound);reflexivity. Qed.
Theorem counter G P c0 off recs p:Emb G P c0 off recs->p<=length recs->
 ctr G(off+p)=stepAll(ctr G off)(firstn p recs).
Proof. intros H Bound;unfold ctr,ctrAt;rewrite(take G P c0 off recs p H Bound),stepAll_append;reflexivity. Qed.
Theorem nonempty_counter G P c0 off recs p t b:Emb G P c0 off recs->p<=length recs->
 ExportRoundsKeysPush.LastCounter(ExportRoundsRecordKeys.idsT(wt t)(firstn p recs))b->
 ExportRoundsRecordKeys.idsT(wt t)(firstn p recs)<>[]->atTable(ctr G(off+p))t=b.
Proof.
 intros H Bound Last Nonempty;rewrite(counter G P c0 off recs p H Bound).
 apply ExportRoundsCounterLast.unique with(values:=ExportRoundsRecordKeys.idsT(wt t)(firstn p recs));
 [apply ExportRoundsCounterLast.counter|exact Last|exact Nonempty].
Qed.
End ExportRoundsEmbedding.
Print Assumptions ExportRoundsEmbedding.nonempty_counter.
