(** Exact value-level mergeResults and ordered collection of source-style
    worker arrays. Runtime scheduling and IO failures are separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedPending CachedRecordEvidence CachedCollectEvidence ExportRoundsSet.
Import ListNotations CachedRecordEvidence.
Unset Implicit Arguments.
Module CachedPoolResults.
Definition put A(tab:list(option A))(entry:nat*A):=ExportRoundsSet.set(option A)tab(fst entry)(Some(snd entry)).
Fixpoint merge A(tab:list(option A))(groups:list(list(nat*A))):=match groups with
 |[]=>tab|rs::rest=>merge A(fold_left(put A)rs tab)rest end.
Lemma set_map A B(f:A->B)xs:forall i v,map f(ExportRoundsSet.set A xs i v)=ExportRoundsSet.set B(map f xs)i(f v).
Proof. induction xs;intros[|i]v;cbn[ExportRoundsSet.set map];f_equal;auto. Qed.
Lemma rows_map A B(f:A->B)rs:forall tab,
 map(option_map f)(fold_left(put A)rs tab)=
 fold_left(put B)(map(fun x=>(fst x,f(snd x)))rs)(map(option_map f)tab).
Proof.
 induction rs as[|[k x]rs IH];intro tab;cbn[fold_left map];[reflexivity|].
 rewrite IH;unfold put;rewrite set_map;reflexivity.
Qed.
Theorem merge_map A B(f:A->B)groups:forall tab,
 map(option_map f)(merge A tab groups)=
 merge B(map(option_map f)tab)(map(map(fun x=>(fst x,f(snd x))))groups).
Proof.
 induction groups as[|rs groups IH];intro tab;cbn[merge map];[reflexivity|].
 rewrite IH,rows_map;reflexivity.
Qed.
Lemma rows_size A rs:forall tab,length(fold_left(put A)rs tab)=length tab.
Proof. induction rs;intro tab;cbn[fold_left];[reflexivity|rewrite IHrs;apply ExportRoundsSet.size]. Qed.
Theorem size A groups:forall tab,length(merge A tab groups)=length tab.
Proof. induction groups;intro tab;cbn[merge];[reflexivity|rewrite IHgroups;apply rows_size]. Qed.
Definition table mode fe pcs groups:=merge(Result mode fe pcs)(repeat None(length pcs))groups.
Definition collect mode fe pcs groups:=CachedPending.collect pcs
 (CachedCollectEvidence.eraseTable mode fe pcs(table mode fe pcs groups))0.
Theorem accepted mode fe pcs groups:collect mode fe pcs groups=inr tt->CachedPending.walk mode fe pcs=inr tt.
Proof. apply CachedCollectEvidence.accepted. Qed.
Theorem erase_merge mode fe pcs groups:CachedCollectEvidence.eraseTable mode fe pcs(table mode fe pcs groups)=
 merge(CachedPending.Result nat)(repeat None(length pcs))
 (map(map(fun x=>(fst x,erase mode fe pcs(snd x))))groups).
Proof.
 unfold CachedCollectEvidence.eraseTable,table;rewrite merge_map,map_repeat;reflexivity.
Qed.
End CachedPoolResults.
Print Assumptions CachedPoolResults.erase_merge.
Print Assumptions CachedPoolResults.accepted.
