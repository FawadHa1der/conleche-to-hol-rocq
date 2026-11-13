(** Actual number-name allocation returns a denoting node and the complete shared name stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNameStorePost
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameNumberRelation AguaLArenaNumberPushCode
  AguaLArenaNumberCallStores AguaLArenaNumberCallFrame AguaLArenaNumberFreshDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNameStorePost
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameNumberRelation AguaLArenaNumberPushCode
  AguaLArenaNumberCallStores AguaLArenaNumberCallFrame AguaLArenaNumberFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberCallAllDenotation.
Local Opaque U W.
Theorem number_call_all_denotes_persistent graph parent p name fuel state pre num j d values final :
  NameStores graph (heap state) -> nameScratchOpen graph=false -> NameDenotes graph pre parent ->
  nameNumberProbe (heap state) (W 0) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  invoke p (exec p fuel) name [W 0;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 0)] /\ locals final=locals state /\
  NamePost graph (NameNum parent (Z.to_nat (U num)))
    (makeHandle (constructorSchema CNum) (W 0) (count (constructorSchema CNum) (heap state) (W 0))) (heap final).
Proof.
  intros All Mode Parent Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Num as [_ [_ [_ [_ [Layout _]]]]].
  destruct (number_call_frame p name fuel state (W 0) pre num j d values final eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (number_call_stores_persistent graph p name fuel state pre num j d values final (W 0)
    All Mode Probe Lookup Run) as [Values [Locals [Stores Protected]]].
  split;[exact Values|];split;[exact Locals|].
  eapply name_post_append;[exact Stores|].
  exact (number_after_denotes graph (heap state) false pre num (W 0) parent Obs Parent Bound
    ltac:(discriminate)).
Qed.
Print Assumptions number_call_all_denotes_persistent.
Theorem number_call_all_denotes_scratch graph parent p name fuel state pre num j d values final :
  NameStores graph (heap state) -> nameScratchOpen graph=true -> NameDenotes graph pre parent ->
  nameNumberProbe (heap state) (W 1) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  invoke p (exec p fuel) name [W 1;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 1)] /\ locals final=locals state /\
  NamePost graph (NameNum parent (Z.to_nat (U num)))
    (makeHandle (constructorSchema CNum) (W 1) (count (constructorSchema CNum) (heap state) (W 1))) (heap final).
Proof.
  intros All Mode Parent Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Num as [_ [_ [_ [_ [_ Layout]]]]].
  destruct (number_call_frame p name fuel state (W 1) pre num j d values final eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (number_call_stores_scratch graph p name fuel state pre num j d values final (W 0)
    All Mode Probe Lookup Run) as [Values [Locals [Stores Protected]]].
  split;[exact Values|];split;[exact Locals|].
  eapply name_post_append;[exact Stores|].
  exact (number_after_denotes graph (heap state) true pre num (W 0) parent Obs Parent Bound
    (fun _=>Mode)).
Qed.
Print Assumptions number_call_all_denotes_scratch.
End AguaLArenaNumberCallAllDenotation.
