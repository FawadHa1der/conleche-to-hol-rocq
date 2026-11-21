(** dependentsChunk's exact optional outer reads and inner array modify.
    The subtraction index agrees with the group key whenever the source
    bucket bounds hold; payloads are appended in source chunk order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyGroups SourceDependencyGroupKeys
 SourcePredictChunk SourcePredictBuckets SourceArrayIndexedFold.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependentsChunk.
Module G:=SourceDependencyGroups.
Module K:=SourceDependencyGroupKeys.
Module P:=SourcePredictChunk.
Module B:=SourcePredictBuckets.
Definition step lo(acc:list(list nat))(g:G.Group):=P.modify(fst g-lo)(fun old=>old++snd g)acc.
Definition groups lo gs acc:=fold_left(step lo)gs acc.
Definition source r lo(acc:list(list nat))(es:list(list G.Group)):=match nth_error es r with
 |Some gs=>groups lo gs acc|None=>acc end.
Definition run edges r lo hi:=SourceArrayIndexedFold.run _ _ (source r lo)edges(repeat[](hi-lo)).
Definition payload r key(es:list(list G.Group)):=match nth_error es r with
 |Some gs=>K.collect key gs|None=>[]end.
Definition Bounded r lo(edges:list(list(list G.Group))):=Forall(fun es=>
 forall gs,nth_error es r=Some gs->Forall(fun g:G.Group=>lo<=fst g)gs)edges.
Lemma groups_size lo gs:forall acc,length(groups lo gs acc)=length acc.
Proof.
 induction gs;intro acc;[reflexivity|].
 change(length(groups lo gs(step lo acc a))=length acc);rewrite IHgs;apply B.modify_length.
Qed.
Lemma groups_read lo gs:Forall(fun g:G.Group=>lo<=fst g)gs->forall acc key old,
 lo<=key->nth_error acc(key-lo)=Some old->
 nth_error(groups lo gs acc)(key-lo)=Some(old++K.collect key gs).
Proof.
 intro Bounds;induction Bounds as[|[d members]rest Lower Tail IH];intros acc key old Key At.
 - cbn[groups fold_left K.collect];rewrite app_nil_r;exact At.
 - change(nth_error(groups lo rest(step lo acc(d,members)))(key-lo)=Some(old++K.collect key((d,members)::rest))).
   pose proof(B.modify_at _ acc(d-lo)(fun old=>old++members)(key-lo))as Next.
   change(nth_error(step lo acc(d,members))(key-lo)=if key-lo=?d-lo then option_map(fun old=>old++members)(nth_error acc(key-lo))else nth_error acc(key-lo))in Next.
   assert(Same:(key-lo=?d-lo)=(key=?d)).
   {apply eq_true_iff_eq;rewrite !Nat.eqb_eq;cbn[fst]in Lower;lia. }
   rewrite Same,At in Next;destruct(key=?d)eqn:Equal;cbn[option_map]in Next.
   + rewrite(IH _ key(old++members)Key Next);cbn[K.collect];rewrite Equal,<-app_assoc;reflexivity.
   + rewrite(IH _ key old Key Next);cbn[K.collect];rewrite Equal;reflexivity.
Qed.
Lemma source_size r lo acc es:length(source r lo acc es)=length acc.
Proof. unfold source;destruct(nth_error es r);[apply groups_size|reflexivity]. Qed.
Lemma source_read r lo es:
 (forall gs,nth_error es r=Some gs->Forall(fun g:G.Group=>lo<=fst g)gs)->forall acc key old,
 lo<=key->nth_error acc(key-lo)=Some old->
 nth_error(source r lo acc es)(key-lo)=Some(old++payload r key es).
Proof.
 intros Bounds acc key old Key At;unfold source,payload;destruct(nth_error es r)as[gs|]eqn:Get.
 - apply groups_read;[exact(Bounds gs eq_refl)|exact Key|exact At].
 - rewrite app_nil_r;exact At.
Qed.
Lemma fold_read r lo edges:Bounded r lo edges->forall acc key old,
 lo<=key->nth_error acc(key-lo)=Some old->
 nth_error(fold_left(source r lo)edges acc)(key-lo)=Some(old++concat(map(payload r key)edges)).
Proof.
 intro Bounds;induction Bounds as[|es rest First Tail IH];intros acc key old Key At.
 - cbn[fold_left map concat];rewrite app_nil_r;exact At.
 - cbn[fold_left map concat];rewrite(IH _ key(old++payload r key es)Key(source_read r lo es First acc key old Key At)),<-app_assoc;reflexivity.
Qed.
Theorem complete edges r lo hi:Bounded r lo edges->forall key,lo<=key->key<hi->
 nth_error(run edges r lo hi)(key-lo)=Some(concat(map(payload r key)edges)).
Proof.
 intros Bounds key Low High;unfold run;rewrite SourceArrayIndexedFold.exact.
 rewrite(fold_read r lo edges Bounds _ key[]Low(B.repeat_at _ [](hi-lo)(key-lo)ltac:(lia)));reflexivity.
Qed.
Theorem size edges r lo hi:length(run edges r lo hi)=hi-lo.
Proof.
 unfold run;rewrite SourceArrayIndexedFold.exact.
 assert(All:forall es acc,length(fold_left(source r lo)es acc)=length acc).
 {intro es;induction es;intro acc;[reflexivity|cbn[fold_left];rewrite IHes;apply source_size]. }
 rewrite All,repeat_length;reflexivity.
Qed.
End SourceDependentsChunk.
Print Assumptions SourceDependentsChunk.complete.
