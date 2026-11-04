(** Finite-map value semantics for the source memo tables. Insertion replaces
    the old key, so length is the number of entries when keys are distinct.
    Pointer/hash accelerations are a separate representation obligation. *)
From Stdlib Require Import Lists.List Bool.Bool.
Import ListNotations.
Unset Implicit Arguments.
Module CachedMap.
Section Map.
Context {K A:Type}(eqK:forall x y:K,{x=y}+{x<>y}).
Definition Map:=list(K*A).
Fixpoint get (m:Map) k:=match m with
  | []=>None|(j,v)::rest=>if eqK k j then Some v else get rest k end.
Definition remove (m:Map) k:=filter(fun p=>if eqK k(fst p)then false else true)m.
Definition put (m:Map) k v:Map:=(k,v)::remove m k.
Definition Valid (P:K->A->Prop)(m:Map):=Forall(fun p=>P(fst p)(snd p))m.
Lemma get_valid : forall P m,Valid P m ->forall k v,get m k=Some v ->P k v.
Proof.
  intros P m hm;induction hm as[|[j w]m hp hm ih];intros k v hg;[discriminate|].
  cbn[get]in hg;destruct(eqK k j)as[he|he].
  - subst k;inversion hg;subst v;exact hp.
  - exact(ih k v hg).
Qed.
Lemma remove_valid : forall P m k,Valid P m ->Valid P(remove m k).
Proof.
  intros P m k hm;unfold Valid,remove in *;rewrite Forall_forall in *.
  intros p hp;apply filter_In in hp as[hp _];exact(hm p hp).
Qed.
Lemma put_valid : forall P m k v,Valid P m ->P k v ->Valid P(put m k v).
Proof. intros;constructor;[assumption|apply remove_valid;assumption]. Qed.
Lemma empty_valid : forall P,Valid P[].
Proof. constructor. Qed.
Lemma get_put_same : forall m k v,get(put m k v)k=Some v.
Proof. intros;cbn[get put];destruct(eqK k k);congruence. Qed.
Lemma get_remove_other : forall m k j,k<>j ->get(remove m k)j=get m j.
Proof.
  induction m as[|[x v]m ih];intros k j hne;[reflexivity|].
  cbn[remove filter fst get];destruct(eqK k x)as[he|he].
  - subst x;destruct(eqK j k);[congruence|apply ih;assumption].
  - cbn[get];destruct(eqK j x);[reflexivity|apply ih;assumption].
Qed.
Lemma get_put_other : forall m k j v,k<>j ->get(put m k v)j=get m j.
Proof.
  intros;cbn[get put];destruct(eqK j k);[congruence|apply get_remove_other;assumption].
Qed.
Lemma remove_keys : forall m k,~In k(map fst(remove m k)).
Proof.
  intros m k h;apply in_map_iff in h as[[j v][he hin]];cbn in he;subst j.
  apply filter_In in hin as[_ hf];cbn in hf;destruct(eqK k k);congruence.
Qed.
Lemma remove_nodup : forall m k,NoDup(map fst m) ->NoDup(map fst(remove m k)).
Proof.
  intros m k;induction m as[|[j v]m ih];intro hn;[constructor|].
  inversion hn as[|x xs ha ht];subst x xs;cbn[remove filter fst].
  destruct(eqK k j);[apply ih;exact ht|].
  cbn[map fst];constructor;[|apply ih;exact ht].
  intro hi;apply in_map_iff in hi as[p[he hp]];apply filter_In in hp as[hp _].
  apply ha;apply in_map_iff;exists p;auto.
Qed.
Lemma put_nodup : forall m k v,NoDup(map fst m) ->NoDup(map fst(put m k v)).
Proof. intros;constructor;[apply remove_keys|apply remove_nodup;assumption]. Qed.
End Map.
End CachedMap.
Print Assumptions CachedMap.get_valid.
Print Assumptions CachedMap.put_nodup.
