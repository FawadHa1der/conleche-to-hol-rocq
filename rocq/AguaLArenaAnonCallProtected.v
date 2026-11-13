(** Actual anonymous-name insertion has the whole constructor footprint.
    The missing nullary key forces count zero and rules out growth by execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode AguaLArenaNullaryCallFootprint
  AguaLArenaProtectedObservations AguaLArenaProtectedAppend.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode AguaLArenaNullaryCallFootprint
  AguaLArenaProtectedObservations AguaLArenaProtectedAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonCallProtected.
Local Opaque U W.
Theorem anon_call_protected p name fuel growth state tier j d values final tb : U tier<2 ->
  NullaryTier unit word NameKind (constructorSchema CAnon) (heap state) tier tb ->
  TierLayout (constructorSchema CAnon) (heap state) tier ->
  storeProbe (constructorSchema CAnon) (heap state) tier (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  invoke p (exec p fuel) name [tier;j] state=Ok (values,final) -> ConstructorFrame CAnon (heap state) (heap final).
Proof.
  intros Tier Rel Layout Probe Lookup Run.
  destruct (nullary_call_footprint unit word NameKind (constructorSchema CAnon) tb tt p name fuel growth state tier j d values final
    ltac:(intros [];reflexivity) (constructor_schema_wf CAnon) eq_refl Rel Layout Probe Lookup Run)
    as [Empty [Values [Output Room]]].
  rewrite Output;apply append_constructor_frame;exact Tier.
Qed.
Print Assumptions anon_call_protected.
End AguaLArenaAnonCallProtected.
