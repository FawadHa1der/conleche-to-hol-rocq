(** Parameter-vector readback preserves all preceding handles and appends
    the newly resolved name. The count-header write cannot alias any entry. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLArenaHandleBitOps AguaLFrontPoolReadList AguaLFrontParamPutModel AguaLFrontParamPutRoom.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLArenaHandleBitOps AguaLFrontPoolReadList AguaLFrontParamPutModel AguaLFrontParamPutRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutValues.
Definition ParamValues m base values:=forall n,(n<List.length values)%nat->
 readWord m(tier0 68)(paramAddress base(W(Z.of_nat n)))=nth n values(W 0).
Definition paramWords m base count:=map(fun n=>readWord m(tier0 68)(paramAddress base(W(Z.of_nat n))))
 (seq 0(Z.to_nat(U count))).
Local Opaque U W add.
Theorem param_entry_unsigned m base count n:ParamSmall m->ParamRoom m base count->0<=Z.of_nat n<=U count->
 U(W(Z.of_nat n))=Z.of_nat n /\U(paramAddress base(W(Z.of_nat n)))=1+U base+Z.of_nat n.
Proof.
 intros Small Room Index;assert(N:U(W(Z.of_nat n))=Z.of_nat n)by(apply word_constant_value;pose proof(U_range count);lia).
 split;[exact N|rewrite(param_address_unsigned m base(W(Z.of_nat n)));[rewrite N;reflexivity|exact Small|unfold ParamRoom in *;rewrite N;lia]].
Qed.
Theorem param_put_append_values m base cursor count value next values:
 ParamSmall m->ParamRoom m base count->U count=Z.of_nat(List.length values)->ParamValues m base values->
 paramPutAppendModel m base cursor count value=Some next->
 exists final,next=ParamPutMore cursor(add count(W 1))final /\ParamValues final base(values++[value]).
Proof.
 intros Small Room Count Values Run;unfold paramPutAppendModel in Run.
 change(add(add(W 1)base)count)with(paramAddress base count)in Run.
 destruct(U(len64 m(tier0 68))<=?U(paramAddress base count))eqn:Capacity;[discriminate|].
 destruct(bound(paramAddress base count)(words m(tier0 68)))eqn:Write;[|discriminate].
 injection Run as Next;subst next;eexists;split;[reflexivity|].
 intros n Inside;rewrite length_app in Inside;cbn[List.length]in Inside.
 destruct(param_entry_unsigned m base count n Small Room ltac:(lia))as[N Index].
 destruct(Nat.lt_ge_cases n(List.length values))as[Before|At].
 - rewrite app_nth1 by exact Before;rewrite read_word_set64_index.
   + apply Values;exact Before.
   + intro Same;apply(f_equal U)in Same;rewrite Index,(param_address_unsigned m base count Small Room),Count in Same;lia.
 - assert(Last:n=List.length values)by lia;subst n;rewrite app_nth2 by lia;rewrite Nat.sub_diag;cbn[nth].
   assert(Same:W(Z.of_nat(List.length values))=count)by(apply U_injective;rewrite N,Count;reflexivity).
   rewrite Same;apply read_word_here;exact Write.
Qed.
Theorem param_values_header m base count values value:
 ParamSmall m->ParamRoom m base count->U count=Z.of_nat(List.length values)->ParamValues m base values->
 ParamValues(set64 m(tier0 68)(W 0)value)base values.
Proof.
 intros Small Room Count Values n Inside;rewrite read_word_set64_index;[apply Values;exact Inside|].
 intro Same;apply(f_equal U)in Same;change(U(W 0))with 0 in Same.
 rewrite(proj2(param_entry_unsigned m base count n Small Room ltac:(lia)))in Same;pose proof(U_range base);lia.
Qed.
Theorem param_values_words m base count values:
 U count=Z.of_nat(List.length values)->ParamValues m base values->paramWords m base count=values.
Proof.
 intros Count Values;unfold paramWords;rewrite Count,Nat2Z.id.
 transitivity(map(fun n=>nth n values(W 0))(seq 0(List.length values))).
 - apply map_ext_in;intros n InN;apply in_seq in InN;apply Values;lia.
 - apply list_from_indices.
Qed.
End AguaLFrontParamPutValues.
Print Assumptions AguaLFrontParamPutValues.param_put_append_values.
