(** Actual string-name push calls produce a recursively interpreted name,
    while retaining a physically aligned full string-name store. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringCallObservation AguaLArenaStringFreshDenotation AguaLArenaStringSemanticPost.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameFreshView AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringCallObservation AguaLArenaStringFreshDenotation AguaLArenaStringSemanticPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringCallDenotation.
Local Opaque U W.
Theorem string_call_denotes_persistent graph parent p name fuel state pre o l h j d values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameStringStore (heap state) false (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 0) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  invoke p (exec p fuel) name [W 0;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 0)] /\ locals final=locals state /\
    StringPost graph parent (namePoolBytes (heap state) o l)
      (makeHandle (constructorSchema CStr) (W 0) (count (constructorSchema CStr) (heap state) (W 0))) (heap final).
Proof.
  intros Obs Parent Store Hash Probe Lookup Run.
  destruct (string_call_observes_persistent graph p name fuel state pre o l h j d values final (W 0)
    Obs Store Hash Probe Lookup Run) as [Values [Locals [Bound [Observed Post]]]].
  split; [exact Values|]; split; [exact Locals|].
  eapply string_post_append; [exact Observed|exact Post|].
  exact (string_after_denotes graph (heap state) false pre (namePoolBytes (heap state) o l) (W 0) parent Obs Parent Bound
    ltac:(discriminate)).
Qed.
Print Assumptions string_call_denotes_persistent.
Theorem string_call_denotes_scratch graph parent p name fuel state pre o l h j d values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameStringStore (heap state) true (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 1) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  invoke p (exec p fuel) name [W 1;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 1)] /\ locals final=locals state /\
    StringPost graph parent (namePoolBytes (heap state) o l)
      (makeHandle (constructorSchema CStr) (W 1) (count (constructorSchema CStr) (heap state) (W 1))) (heap final).
Proof.
  intros Obs Parent Store Hash Probe Lookup Run.
  assert (Open:nameScratchOpen graph=true).
  { pose proof Store as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (string_call_observes_scratch graph p name fuel state pre o l h j d values final (W 0) true
    Obs Store Hash Probe Lookup Run) as [Values [Locals [Bound [Observed Post]]]].
  split; [exact Values|]; split; [exact Locals|].
  eapply string_post_append; [exact Observed|exact Post|].
  exact (string_after_denotes graph (heap state) true pre (namePoolBytes (heap state) o l) (W 0) parent Obs Parent Bound
    (fun _=>Open)).
Qed.
Print Assumptions string_call_denotes_scratch.
End AguaLArenaStringCallDenotation.
