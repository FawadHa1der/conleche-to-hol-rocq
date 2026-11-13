(** Actual numeric-name push calls produce a recursively interpreted name,
    while retaining a physically aligned full numeric-name store. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberCallObservation AguaLArenaNumberFreshDenotation AguaLArenaNumberSemanticPost.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberCallObservation AguaLArenaNumberFreshDenotation AguaLArenaNumberSemanticPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberCallDenotation.
Local Opaque U W.
Theorem number_call_denotes_persistent graph parent p name fuel state pre num j d values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameNumberStore (heap state) false (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  nameNumberProbe (heap state) (W 0) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  invoke p (exec p fuel) name [W 0;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 0)] /\ locals final=locals state /\
    NumberPost graph parent num
      (makeHandle (constructorSchema CNum) (W 0) (count (constructorSchema CNum) (heap state) (W 0))) (heap final).
Proof.
  intros Obs Parent Store Probe Lookup Run.
  destruct (number_call_observes_persistent graph p name fuel state pre num j d values final (W 0)
    Obs Store Probe Lookup Run) as [Values [Locals [Bound [Observed Post]]]].
  split; [exact Values|]; split; [exact Locals|].
  eapply number_post_append; [exact Observed|exact Post|].
  exact (number_after_denotes graph (heap state) false pre num (W 0) parent Obs Parent Bound
    ltac:(discriminate)).
Qed.
Print Assumptions number_call_denotes_persistent.
Theorem number_call_denotes_scratch graph parent p name fuel state pre num j d values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameNumberStore (heap state) true (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  nameNumberProbe (heap state) (W 1) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  invoke p (exec p fuel) name [W 1;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 1)] /\ locals final=locals state /\
    NumberPost graph parent num
      (makeHandle (constructorSchema CNum) (W 1) (count (constructorSchema CNum) (heap state) (W 1))) (heap final).
Proof.
  intros Obs Parent Store Probe Lookup Run.
  assert (Open:nameScratchOpen graph=true).
  { pose proof Store as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (number_call_observes_scratch graph p name fuel state pre num j d values final (W 0) true
    Obs Store Probe Lookup Run) as [Values [Locals [Bound [Observed Post]]]].
  split; [exact Values|]; split; [exact Locals|].
  eapply number_post_append; [exact Observed|exact Post|].
  exact (number_after_denotes graph (heap state) true pre num (W 0) parent Obs Parent Bound
    (fun _=>Open)).
Qed.
Print Assumptions number_call_denotes_scratch.
End AguaLArenaNumberCallDenotation.
