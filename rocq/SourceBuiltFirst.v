(** The source buildShard nested folds keep the first matching absolute
    counter in chunk order, including duplicate-name inputs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceBaseInsert SourceBaseBuilder SourceBaseFirst.
Import ListNotations SourceDeferredBase SourceBaseInsert SourceBaseBuilder.
Unset Implicit Arguments.
Module SourceBuiltFirst.
Definition counters offs buckets s ts:=concat(map(fun t=>map(fun i=>nth t offs 0+i)(bucket buckets t s))ts).
Lemma fold_lookup slots offs buckets s ts:forall m n,
 get(fold_left(fun acc t=>shardInsert slots(nth t offs 0)(bucket buckets t s)acc)ts m)n=
 match get m n with Some value=>Some value|None=>SourceBaseFirst.first slots 0(counters offs buckets s ts)n end.
Proof.
 induction ts;intros m n;[cbn[fold_left counters map concat SourceBaseFirst.first];destruct(get m n);reflexivity|].
 cbn[fold_left];rewrite IHts,SourceBaseFirst.inserted,SourceBaseFirst.shifted.
 cbn[counters map concat];rewrite SourceBaseFirst.append.
 destruct(get m n);[reflexivity|].
 destruct(SourceBaseFirst.first slots 0(map(fun i=>nth a offs 0+i)(bucket buckets a s))n);reflexivity.
Qed.
Theorem shard slots offs buckets s n:get(buildShard slots offs buckets s)n=
 SourceBaseFirst.first slots 0(counters offs buckets s(seq 0(length buckets)))n.
Proof. unfold buildShard;rewrite fold_lookup;reflexivity. Qed.
End SourceBuiltFirst.
Print Assumptions SourceBuiltFirst.shard.
