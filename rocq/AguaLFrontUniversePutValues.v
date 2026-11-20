(** Exact physical readback after appending one resolved level handle.
    Every previous element remains unchanged and the new cell holds value. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaHandleBitOps
 AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolReadback AguaLFrontPoolReadList
 AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontUniversePutModel AguaLFrontUniversePutRoom.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaHandleBitOps
 AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolReadback AguaLFrontPoolReadList
 AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontUniversePutModel AguaLFrontUniversePutRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutValues.
Definition PoolValues m top values:=forall n,(n<List.length values)%nat->
 poolRead m(add top(W(Z.of_nat n)))=nth n values(W 0).
Local Opaque U W add poolIndex poolTier poolRead.
Theorem universe_put_append_values m top cursor count value next values:
 PoolSmall m->PoolRoom m top count->U count=Z.of_nat(List.length values)->PoolValues m top values->
 universePutAppendModel m(poolTier top)(poolIndex top)cursor count value=Some next->
 exists final,next=UniversePutMore cursor(add count(W 1))final /\PoolValues final top(values++[value]).
Proof.
 intros Small Room Count Values Run.
 destruct(universe_put_append_room m top cursor count value next Small Room Run)as[after[Next[Advanced AfterRoom]]].
 subst next;unfold universePutAppendModel in Run.
 destruct(U(len64 m(tierA 0(poolTier top)))<=?U(add(poolIndex top)count))eqn:Capacity;[discriminate|].
 destruct(bound(add(poolIndex top)count)(words m(tierA 0(poolTier top))))eqn:Write;[|discriminate].
 injection Run as Memory;subst after.
 exists(set64 m(tierA 0(poolTier top))(add(poolIndex top)count)value);split;[reflexivity|].
 assert(Length:U(poolIndex top)+Z.of_nat(List.length values)+1<1099511627776).
 { pose proof(pool_small_selected m(poolTier top)Small);unfold PoolRoom in AfterRoom;rewrite size_set64,Advanced,Count in AfterRoom;lia. }
 intros n Inside;rewrite length_app in Inside;cbn[List.length]in Inside.
 assert(N:U(W(Z.of_nat n))=Z.of_nat n)by(apply word_constant_value;pose proof(pool_index_bound top);unfold wordModulus;lia).
 assert(Bound:U(poolIndex top)+U(W(Z.of_nat n))<1099511627776)by(rewrite N;lia).
 rewrite pool_read_resolved by exact Bound.
 destruct(Nat.lt_ge_cases n(List.length values))as[Before|At].
 - rewrite app_nth1 by exact Before.
   rewrite read_word_set64_index.
   + rewrite <-pool_read_resolved by exact Bound;apply Values;exact Before.
   + intro Same;apply(f_equal U)in Same.
     rewrite !add_unsigned,!Z.mod_small in Same;pose proof(U_range count);pose proof(pool_index_bound top);rewrite N in *;unfold wordModulus;lia.
 - assert(Last:n=List.length values)by lia;subst n.
   rewrite app_nth2 by lia;rewrite Nat.sub_diag;cbn[nth].
   assert(Same:W(Z.of_nat(List.length values))=count)by(apply U_injective;rewrite N,Count;reflexivity).
   rewrite Same;apply read_word_here;exact Write.
Qed.
Theorem pool_values_words m top count values:
 U count=Z.of_nat(List.length values)->PoolValues m top values->poolWords m top count=values.
Proof.
 intros Count Values;unfold poolWords;rewrite Count,Nat2Z.id.
 change(W 0)with(W(Z.of_nat 0));rewrite pool_words_sequence.
 transitivity(map(fun n=>nth n values(W 0))(seq 0(List.length values))).
 - apply map_ext_in;intros n InN;apply in_seq in InN;apply Values;lia.
 - apply list_from_indices.
Qed.
End AguaLFrontUniversePutValues.
Print Assumptions AguaLFrontUniversePutValues.universe_put_append_values.
Print Assumptions AguaLFrontUniversePutValues.pool_values_words.
