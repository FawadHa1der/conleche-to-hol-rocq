(** depsChunk's record loop produces each dependency's complete ascending
    subsequence of records. Source recDeps uniqueness discharges the
    inner-loop once-only premise. *)
From Stdlib Require Import Lists.List Sorting.Sorted Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceInstallDependencyCounts SourceDependencyGroups
 SourceDependencyGroupFold SourceDependencyGroupRead.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyGroupedChunk.
Module D:=SourceInstallDependencyCounts.
Module G:=SourceDependencyGroups.
Module F:=SourceDependencyGroupFold.
Module R:=SourceDependencyGroupRead.
Section Source.
Variables(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Declaration).
Definition member key k:=if in_dec Nat.eq_dec key(D.dependencies hash base gate ds k)then true else false.
Definition records keys s:=fold_left(fun s k=>F.run(D.dependencies hash base gate ds k)k s)keys s.
Definition run lo hi:=records(seq lo(hi-lo))G.empty.
Theorem indexed keys:forall s,G.Indexed s->G.Indexed(records keys s).
Proof. induction keys;intros s Valid;[exact Valid|cbn[records fold_left];apply IHkeys;apply F.indexed;exact Valid]. Qed.
Theorem read keys:forall s,G.Indexed s->forall key,
 R.read(records keys s)key=R.read s key++filter(member key)keys.
Proof.
 induction keys as[|k rest IH];intros s Valid key.
 - cbn[records fold_left filter];rewrite app_nil_r;reflexivity.
 - cbn[records fold_left];fold(records rest(F.run(D.dependencies hash base gate ds k)k s)).
   rewrite(IH _ (F.indexed _ k s Valid)key),(F.read _ k(D.distinct hash base gate ds k)s Valid key).
   cbn[filter];unfold member;destruct(in_dec Nat.eq_dec key(D.dependencies hash base gate ds k));[rewrite<-app_assoc;reflexivity|reflexivity].
Qed.
Theorem complete lo hi:G.Indexed(run lo hi) /\ forall key,
 R.read(run lo hi)key=filter(member key)(seq lo(hi-lo)).
Proof.
 split;[apply indexed;apply G.initial|intro key;unfold run;rewrite(read _ G.empty G.initial key);reflexivity].
Qed.
Theorem no_duplicate lo hi key:NoDup(R.read(run lo hi)key).
Proof. rewrite(proj2(complete lo hi)key);apply NoDup_filter;apply seq_NoDup. Qed.
Lemma sequence_strict n:forall start,StronglySorted Nat.lt(seq start n).
Proof.
 induction n;intro start;[constructor|cbn[seq];constructor;[apply IHn|]].
 rewrite Forall_forall;intros value Member;apply in_seq in Member;lia.
Qed.
Lemma filter_strict xs:StronglySorted Nat.lt xs->forall keep,StronglySorted Nat.lt(filter keep xs).
Proof.
 intro Ordered;induction Ordered as[|x rest Tail IH Lower];intro keep;[constructor|].
 cbn[filter];destruct(keep x);[constructor;[apply IH|]|apply IH].
 rewrite Forall_forall in *;intros value Member;apply filter_In in Member;apply Lower;exact(proj1 Member).
Qed.
Theorem ascending lo hi key:StronglySorted Nat.lt(R.read(run lo hi)key).
Proof. rewrite(proj2(complete lo hi)key);apply filter_strict;apply sequence_strict. Qed.
End Source.
End SourceDependencyGroupedChunk.
Print Assumptions SourceDependencyGroupedChunk.complete.
Print Assumptions SourceDependencyGroupedChunk.ascending.
