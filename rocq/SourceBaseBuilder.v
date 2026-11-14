(** Actual chunk/shard folds construct counter-injectivity. No correctness of
    prediction, shard scheduling, or duplicate freedom is assumed here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceBaseInsert.
Import ListNotations SourceDeferredBase SourceBaseInsert.
Unset Implicit Arguments.
Module SourceBaseBuilder.
Definition bucket(buckets:list(list(list nat)))t s:=
 match nth_error buckets t with None=>[]|Some chunk=>nth s chunk [] end.
Definition buildShard slots(offs:list nat)buckets s:=
 fold_left(fun m t=>shardInsert slots(nth t offs 0)(bucket buckets t s)m)
 (seq 0(length buckets))[].
Theorem shard_slots slots offs buckets s:SlotsOf slots(buildShard slots offs buckets s).
Proof.
 unfold buildShard;generalize(seq 0(length buckets));intro ts.
 assert(Fold:forall m,SlotsOf slots m->SlotsOf slots
  (fold_left(fun m t=>shardInsert slots(nth t offs 0)(bucket buckets t s)m)ts m)).
 {induction ts as[|t ts IH];intros m Held;[exact Held|].
  cbn[fold_left];apply IH,SourceBaseInsert.shard_slots;exact Held. }
 apply Fold,empty.
Qed.
Theorem base_injective hash slots B:
 (forall m,In m B->SlotsOf slots m)->BaseInj hash B.
Proof.
 intro All;assert(Lookup:forall n c x,baseGet hash B n=Some(c,x)->
  exists s,nth_error slots c=Some s /\ fst s=n).
 {intros n c x Found;unfold baseGet in Found.
  destruct(nth_error B(shard hash n(length B)))as[m|]eqn:Shard;[|discriminate].
  assert(Member:In m B)by(eapply nth_error_In;exact Shard).
  exact(All m Member n c x Found). }
 intros n m c x y Left Right.
 destruct(Lookup n c x Left)as[s[At Name]],(Lookup m c y Right)as[t[At' Name']].
 congruence.
Qed.
Definition BuiltShard slots offs buckets:={m:list(Name*Entry)|exists s,m=buildShard slots offs buckets s}.
Definition buildBase slots offs buckets(shards:list(BuiltShard slots offs buckets)):=map (@proj1_sig _ _)shards.
Theorem built_base_injective hash slots offs buckets shards:
 BaseInj hash(buildBase slots offs buckets shards).
Proof.
 apply(base_injective hash slots);intros m Member;apply in_map_iff in Member.
 destruct Member as[[m'[s Built]][Same Member]];cbn in Same;subst m;subst m';apply shard_slots.
Qed.
Theorem direct_base_injective hash slots offs buckets ids:
 BaseInj hash(map(buildShard slots offs buckets)ids).
Proof.
 apply(base_injective hash slots);intros m Member;apply in_map_iff in Member.
 destruct Member as[s[Same Member]];subst m;apply shard_slots.
Qed.
End SourceBaseBuilder.
Print Assumptions SourceBaseBuilder.built_base_injective.
Print Assumptions SourceBaseBuilder.direct_base_injective.
