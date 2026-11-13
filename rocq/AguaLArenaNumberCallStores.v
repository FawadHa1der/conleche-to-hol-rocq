(** Actual number-name insertion preserves the complete shared three-store invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStores AguaLArenaNameNumberRelation
  AguaLArenaNumberPushCode AguaLArenaNumberCallObservation AguaLArenaNumberFreshDenotation
  AguaLArenaNumberCallProtected AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStores AguaLArenaNameNumberRelation
  AguaLArenaNumberPushCode AguaLArenaNumberCallObservation AguaLArenaNumberFreshDenotation
  AguaLArenaNumberCallProtected AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLArenaNumberCallStores.
Local Opaque U W.
Theorem number_call_stores_persistent graph p name fuel state pre num j d values final dd :
  NameStores graph (heap state) -> nameScratchOpen graph=false ->
  nameNumberProbe (heap state) (W 0) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  invoke p (exec p fuel) name [W 0;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 0)] /\ locals final=locals state /\
  NameStores (numberAfter graph (heap state) false pre num dd) (heap final) /\
  ConstructorFrame CNum (heap state) (heap final).
Proof.
  intros All Mode Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Num as Rel;rewrite Mode in Rel.
  pose proof Rel as [_ [_ [_ [_ [Layout _]]]]].
  pose proof (number_call_protected p name fuel state (W 0) pre num j d values final
    eq_refl Layout Probe Lookup Run) as Frame.
  destruct (number_call_observes_persistent graph p name fuel state pre num j d values final dd
    Obs Rel Probe Lookup Run) as [Values [Locals [Bound [After Store]]]].
  split;[exact Values|];split;[exact Locals|];split;[|exact Frame].
  apply name_stores_number_after;[exact Frame|exact All|exact After|].
  rewrite Mode;exact Store.
Qed.
Print Assumptions number_call_stores_persistent.
Theorem number_call_stores_scratch graph p name fuel state pre num j d values final dd :
  NameStores graph (heap state) -> nameScratchOpen graph=true ->
  nameNumberProbe (heap state) (W 1) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush ->
  invoke p (exec p fuel) name [W 1;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 1)] /\ locals final=locals state /\
  NameStores (numberAfter graph (heap state) true pre num dd) (heap final) /\
  ConstructorFrame CNum (heap state) (heap final).
Proof.
  intros All Mode Probe Lookup Run;pose proof All as [Obs [Anon [Str Num]]].
  pose proof Num as Rel;rewrite Mode in Rel.
  pose proof Rel as [_ [_ [_ [_ [_ Layout]]]]].
  pose proof (number_call_protected p name fuel state (W 1) pre num j d values final
    eq_refl Layout Probe Lookup Run) as Frame.
  destruct (number_call_observes_scratch graph p name fuel state pre num j d values final dd true
    Obs Rel Probe Lookup Run) as [Values [Locals [Bound [After Store]]]].
  split;[exact Values|];split;[exact Locals|];split;[|exact Frame].
  apply name_stores_number_after;[exact Frame|exact All|exact After|].
  rewrite Mode;exact Store.
Qed.
Print Assumptions number_call_stores_scratch.
End AguaLArenaNumberCallStores.
