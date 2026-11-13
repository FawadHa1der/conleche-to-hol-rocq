(** Complete numeric-name allocation preserves the observed name graph,
    including every pooled byte of all pre-existing string names. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaTable AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameFreshView AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberPushInvoke AguaLArenaNumberCallFrame AguaLArenaNumberNameObservation AguaLArenaNumberFreshDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaTable AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameFreshView AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberPushInvoke AguaLArenaNumberCallFrame AguaLArenaNumberNameObservation AguaLArenaNumberFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberCallObservation.
Local Opaque U W fnvPair.
Theorem number_call_observes_persistent graph p name fuel state pre num j d values final dd :
  NameObserved graph (heap state) ->
  NameNumberStore (heap state) false (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  nameNumberProbe (heap state) (W 0) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  invoke p (exec p fuel) name [W 0;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 0)] /\ locals final=locals state /\
  U (count (constructorSchema CNum) (heap state) (W 0))<67108864 /\
  NameObserved (numberAfter graph (heap state) false pre num dd) (heap final) /\
  NameNumberStore (heap final) false
    (numRows (persistentNames (numberAfter graph (heap state) false pre num dd)))
    (numRows (scratchNames (numberAfter graph (heap state) false pre num dd))).
Proof.
  intros Obs Store Probe Lookup Run; pose proof Store as [_ [_ [_ [_ [Layout _]]]]].
  destruct (number_call_frame p name fuel state (W 0) pre num j d values final
    eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (number_push_persistent p name fuel state pre num j d dd values final
    (numRows (persistentNames graph)) (numRows (scratchNames graph)) Store Probe Lookup Run)
    as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold numberAfter; cbn [nameTierWord]; rewrite <-with_num_graph_persistent.
    eapply num_frame_name_observed with (m:=heap state) (t:=W 0) (vs:=[pre;num]) (j:=j)
      (i:=count (constructorSchema CNum) (heap state) (W 0)) (q:=fnvPair pre num) (on:=false);
      [exact Frame|reflexivity|exact Obs|exact Post].
  - exact Post.
Qed.
Print Assumptions number_call_observes_persistent.
Theorem number_call_observes_scratch graph p name fuel state pre num j d values final dd on :
  NameObserved graph (heap state) ->
  NameNumberStore (heap state) on (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  nameNumberProbe (heap state) (W 1) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  invoke p (exec p fuel) name [W 1;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 1)] /\ locals final=locals state /\
  U (count (constructorSchema CNum) (heap state) (W 1))<67108864 /\
  NameObserved (numberAfter graph (heap state) true pre num dd) (heap final) /\
  NameNumberStore (heap final) on
    (numRows (persistentNames (numberAfter graph (heap state) true pre num dd)))
    (numRows (scratchNames (numberAfter graph (heap state) true pre num dd))).
Proof.
  intros Obs Store Probe Lookup Run; pose proof Store as [_ [_ [_ [_ [_ Layout]]]]].
  destruct (number_call_frame p name fuel state (W 1) pre num j d values final
    eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (number_push_scratch p name fuel state pre num j d dd values final on
    (numRows (persistentNames graph)) (numRows (scratchNames graph)) Store Probe Lookup Run)
    as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold numberAfter; cbn [nameTierWord]; rewrite <-with_num_graph_scratch.
    eapply num_frame_name_observed with (m:=heap state) (t:=W 1) (vs:=[pre;num]) (j:=j)
      (i:=count (constructorSchema CNum) (heap state) (W 1)) (q:=fnvPair pre num) (on:=on);
      [exact Frame|reflexivity|exact Obs|exact Post].
  - exact Post.
Qed.
Print Assumptions number_call_observes_scratch.
End AguaLArenaNumberCallObservation.
