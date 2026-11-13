(** Actual string-name allocation returns a denoting node and the complete shared name stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNameStorePost
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode
  AguaLArenaStringCallStores AguaLArenaStringCallFrame AguaLArenaStringFreshDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNameStorePost
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode
  AguaLArenaStringCallStores AguaLArenaStringCallFrame AguaLArenaStringFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringCallAllDenotation.
Local Opaque U W.
Theorem string_call_all_denotes_persistent graph parent p name fuel state pre o l h j d values final :
  NameStores graph (heap state) -> nameScratchOpen graph=false -> NameDenotes graph pre parent ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 0) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  invoke p (exec p fuel) name [W 0;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 0)] /\ locals final=locals state /\
  NamePost graph (NameStr parent (namePoolBytes (heap state) o l))
    (makeHandle (constructorSchema CStr) (W 0) (count (constructorSchema CStr) (heap state) (W 0))) (heap final).
Proof.
  intros All Mode Parent Hash Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Str as [_ [_ [_ [_ [Layout _]]]]].
  destruct (string_call_frame p name fuel state (W 0) pre o l h j d values final eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (string_call_stores_persistent graph p name fuel state pre o l h j d values final (W 0)
    All Mode Hash Probe Lookup Run) as [Values [Locals [Stores Protected]]].
  split;[exact Values|];split;[exact Locals|].
  eapply name_post_append;[exact Stores|].
  exact (string_after_denotes graph (heap state) false pre (namePoolBytes (heap state) o l) (W 0) parent Obs Parent Bound
    ltac:(discriminate)).
Qed.
Print Assumptions string_call_all_denotes_persistent.
Theorem string_call_all_denotes_scratch graph parent p name fuel state pre o l h j d values final :
  NameStores graph (heap state) -> nameScratchOpen graph=true -> NameDenotes graph pre parent ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 1) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  invoke p (exec p fuel) name [W 1;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 1)] /\ locals final=locals state /\
  NamePost graph (NameStr parent (namePoolBytes (heap state) o l))
    (makeHandle (constructorSchema CStr) (W 1) (count (constructorSchema CStr) (heap state) (W 1))) (heap final).
Proof.
  intros All Mode Parent Hash Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Str as [_ [_ [_ [_ [_ Layout]]]]].
  destruct (string_call_frame p name fuel state (W 1) pre o l h j d values final eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (string_call_stores_scratch graph p name fuel state pre o l h j d values final (W 0)
    All Mode Hash Probe Lookup Run) as [Values [Locals [Stores Protected]]].
  split;[exact Values|];split;[exact Locals|].
  eapply name_post_append;[exact Stores|].
  exact (string_after_denotes graph (heap state) true pre (namePoolBytes (heap state) o l) (W 0) parent Obs Parent Bound
    (fun _=>Mode)).
Qed.
Print Assumptions string_call_all_denotes_scratch.
End AguaLArenaStringCallAllDenotation.
