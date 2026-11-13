(** Actual string-name insertion preserves the complete shared three-store invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStores AguaLArenaNameStringRelation
  AguaLArenaStringPushCode AguaLArenaStringCallObservation AguaLArenaStringFreshDenotation
  AguaLArenaStringCallProtected AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStores AguaLArenaNameStringRelation
  AguaLArenaStringPushCode AguaLArenaStringCallObservation AguaLArenaStringFreshDenotation
  AguaLArenaStringCallProtected AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLArenaStringCallStores.
Local Opaque U W.
Theorem string_call_stores_persistent graph p name fuel state pre o l h j d values final dd :
  NameStores graph (heap state) -> nameScratchOpen graph=false ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 0) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  invoke p (exec p fuel) name [W 0;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 0)] /\ locals final=locals state /\
  NameStores (stringAfter graph (heap state) false pre (namePoolBytes (heap state) o l) dd) (heap final) /\
  ConstructorFrame CStr (heap state) (heap final).
Proof.
  intros All Mode Hash Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Str as Rel;rewrite Mode in Rel.
  pose proof Rel as [_ [_ [_ [_ [Layout _]]]]].
  pose proof (string_call_protected p name fuel state (W 0) pre o l h j d values final
    eq_refl Layout Probe Lookup Run) as Frame.
  destruct (string_call_observes_persistent graph p name fuel state pre o l h j d values final dd
    Obs Rel Hash Probe Lookup Run) as [Values [Locals [Bound [After Store]]]].
  split;[exact Values|];split;[exact Locals|];split;[|exact Frame].
  apply name_stores_string_after;[exact Frame|exact All|exact After|].
  rewrite Mode;exact Store.
Qed.
Print Assumptions string_call_stores_persistent.
Theorem string_call_stores_scratch graph p name fuel state pre o l h j d values final dd :
  NameStores graph (heap state) -> nameScratchOpen graph=true ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 1) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush ->
  invoke p (exec p fuel) name [W 1;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 1)] /\ locals final=locals state /\
  NameStores (stringAfter graph (heap state) true pre (namePoolBytes (heap state) o l) dd) (heap final) /\
  ConstructorFrame CStr (heap state) (heap final).
Proof.
  intros All Mode Hash Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Str as Rel;rewrite Mode in Rel.
  pose proof Rel as [_ [_ [_ [_ [_ Layout]]]]].
  pose proof (string_call_protected p name fuel state (W 1) pre o l h j d values final
    eq_refl Layout Probe Lookup Run) as Frame.
  destruct (string_call_observes_scratch graph p name fuel state pre o l h j d values final dd true
    Obs Rel Hash Probe Lookup Run) as [Values [Locals [Bound [After Store]]]].
  split;[exact Values|];split;[exact Locals|];split;[|exact Frame].
  apply name_stores_string_after;[exact Frame|exact All|exact After|].
  rewrite Mode;exact Store.
Qed.
Print Assumptions string_call_stores_scratch.
End AguaLArenaStringCallStores.
