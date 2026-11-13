(** A missing nullary key forces the exact zero count. This connects the
    real probe result to the complete source call's exact append footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppend AguaLArenaAppendContracts
  AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushInvoke.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppend AguaLArenaAppendContracts
  AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushInvoke.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryCallFootprint.
Local Opaque U W.
Theorem nullary_probe_empty A D k schema m tier tb (key:A) j d :
  (forall a,a=key) -> NullaryTier A D k schema m tier tb -> TierLayout schema m tier ->
  storeProbe schema m tier (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  count schema m tier=W 0.
Proof.
  intros Unique Rel Layout Probe.
  apply (nullary_missing_count A D k schema m tier tb key Unique Rel).
  assert (Match:RecordMatch A (fun _ _ _ _=>True) (fun _=>true) m tier key).
  { intros i a _; split; [intro; apply Unique|intro; reflexivity]. }
  assert (Query:QueryKey (fun _ _ _ key=>key=W 0) (fun _=>true) m tier true (W 0)).
  { intros i K Same; split; [intro; exact Same|intros; reflexivity]. }
  apply store_probe_miss with (s:=schema) (R:=fun _ _ _ _=>True) (hash:=fun _ _ _=>nullaryHash)
    (KP:=fun _ _ _ key=>key=W 0) (m:=m) (t:=tier) (mt:=fun _=>true) (ex:=true) (q:=W 0)
    (qhash:=nullaryHash) (j:=j) (d:=d); try assumption; intros; reflexivity.
Qed.
Theorem nullary_call_footprint A D k schema tb (key:A) p name fuel growth state tier j d values final :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 ->
  NullaryTier A D k schema (heap state) tier tb -> TierLayout schema (heap state) tier ->
  storeProbe schema (heap state) tier (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  invoke p (exec p fuel) name [tier;j] state=Ok (values,final) ->
  count schema (heap state) tier=W 0 /\ values=[W 0] /\
  final=State (appendRecord schema (heap state) tier [W 0] j (W 0) (W 0)) (locals state) /\
  PushRoom schema (heap state) tier.
Proof.
  intros Unique WF Width Rel Layout Probe Lookup Run.
  pose proof (nullary_probe_empty A D k schema (heap state) tier tb key j d Unique Rel Layout Probe) as Empty.
  split; [exact Empty|].
  exact (nullary_push_invoke p name fuel schema growth state tier j values final WF Width Layout Empty Lookup Run).
Qed.
Print Assumptions nullary_call_footprint.
End AguaLArenaNullaryCallFootprint.
