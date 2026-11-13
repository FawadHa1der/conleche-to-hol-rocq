(** Complete string-name allocation preserves the observed name graph,
    including every pooled byte of all pre-existing string names. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaTable AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringPushInvoke AguaLArenaStringCallFrame AguaLArenaStringNameObservation AguaLArenaStringFreshDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaTable AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringPushInvoke AguaLArenaStringCallFrame AguaLArenaStringNameObservation AguaLArenaStringFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringCallObservation.
Local Opaque U W fnvPair.
Theorem string_call_observes_persistent graph p name fuel state pre o l h j d values final dd :
  NameObserved graph (heap state) ->
  NameStringStore (heap state) false (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 0) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  invoke p (exec p fuel) name [W 0;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 0)] /\ locals final=locals state /\
  U (count (constructorSchema CStr) (heap state) (W 0))<67108864 /\
  NameObserved (stringAfter graph (heap state) false pre (namePoolBytes (heap state) o l) dd) (heap final) /\
  NameStringStore (heap final) false
    (strRows (persistentNames (stringAfter graph (heap state) false pre (namePoolBytes (heap state) o l) dd)))
    (strRows (scratchNames (stringAfter graph (heap state) false pre (namePoolBytes (heap state) o l) dd))).
Proof.
  intros Obs Store Hash Probe Lookup Run; pose proof Store as [_ [_ [_ [_ [Layout _]]]]].
  destruct (string_call_frame p name fuel state (W 0) pre o l h j d values final
    eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (string_push_persistent p name fuel state pre o l h j d dd values final
    (strRows (persistentNames graph)) (strRows (scratchNames graph)) Store Hash Probe Lookup Run)
    as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold stringAfter; cbn [nameTierWord]; rewrite <-with_str_graph_persistent.
    eapply str_frame_name_observed with (m:=heap state) (t:=W 0) (vs:=[pre;o;l;h]) (j:=j)
      (i:=count (constructorSchema CStr) (heap state) (W 0)) (q:=h) (on:=false);
      [exact Frame|reflexivity|exact Obs|exact Post].
  - exact Post.
Qed.
Print Assumptions string_call_observes_persistent.
Theorem string_call_observes_scratch graph p name fuel state pre o l h j d values final dd on :
  NameObserved graph (heap state) ->
  NameStringStore (heap state) on (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 1) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  invoke p (exec p fuel) name [W 1;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 1)] /\ locals final=locals state /\
  U (count (constructorSchema CStr) (heap state) (W 1))<67108864 /\
  NameObserved (stringAfter graph (heap state) true pre (namePoolBytes (heap state) o l) dd) (heap final) /\
  NameStringStore (heap final) on
    (strRows (persistentNames (stringAfter graph (heap state) true pre (namePoolBytes (heap state) o l) dd)))
    (strRows (scratchNames (stringAfter graph (heap state) true pre (namePoolBytes (heap state) o l) dd))).
Proof.
  intros Obs Store Hash Probe Lookup Run; pose proof Store as [_ [_ [_ [_ [_ Layout]]]]].
  destruct (string_call_frame p name fuel state (W 1) pre o l h j d values final
    eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (string_push_scratch p name fuel state pre o l h j d dd values final on
    (strRows (persistentNames graph)) (strRows (scratchNames graph)) Store Hash Probe Lookup Run)
    as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold stringAfter; cbn [nameTierWord]; rewrite <-with_str_graph_scratch.
    eapply str_frame_name_observed with (m:=heap state) (t:=W 1) (vs:=[pre;o;l;h]) (j:=j)
      (i:=count (constructorSchema CStr) (heap state) (W 1)) (q:=h) (on:=on);
      [exact Frame|reflexivity|exact Obs|exact Post].
  - exact Post.
Qed.
Print Assumptions string_call_observes_scratch.
End AguaLArenaStringCallObservation.
