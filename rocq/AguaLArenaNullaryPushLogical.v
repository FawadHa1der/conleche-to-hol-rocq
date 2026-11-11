(** Actual successful nullary push calls preserve the full logical two-tier store.
    All zero/anonymous record/query contracts are discharged here. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendStore AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushInvoke.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendStore AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushInvoke.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryPushLogical.
Local Opaque U W.
Theorem nullary_push_persistent A D k schema (key:A) p name fuel growth state persistent scratch j d values final dd :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 ->
  NullaryStore A D k schema (heap state) false persistent scratch ->
  storeProbe schema (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
  NullaryStore A D k schema (heap final) false (push (fun _ _=>true) persistent key dd (decode (makeHandle schema (W 0) (W 0)))) scratch.
Proof.
  intros Unique WF Width Rel Probe Lookup Run.
  pose proof Rel as [[Ctl Base] [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Match:RecordMatch A (fun _ _ _ _=>True) (fun _=>true) (heap state) (W 0) key).
  { intros i a _; split; [intro; apply Unique|intro; reflexivity]. }
  assert (Query:QueryKey (fun _ _ _ key=>key=W 0) (fun _=>true) (heap state) (W 0) true (W 0)).
  { intros i K Same; split; [intro; exact Same|intros; reflexivity]. }
  assert (Miss:find (fun _ _=>true) persistent key=None).
  { apply store_probe_miss with (s:=schema) (R:=fun _ _ _ _=>True) (hash:=fun _ _ _=>nullaryHash)
      (KP:=fun _ _ _ key=>key=W 0) (m:=heap state) (t:=W 0) (mt:=fun _=>true) (ex:=true) (q:=W 0)
      (qhash:=nullaryHash) (j:=j) (d:=d); try assumption; intros; reflexivity. }
  pose proof (nullary_missing_count A D k schema (heap state) (W 0) persistent key Unique Persistent Miss) as Empty.
  destruct (nullary_push_invoke p name fuel schema growth state (W 0) j values final WF Width Layout0 Empty Lookup Run)
    as [Values [Output Room]].
  assert (Updated:NullaryStore A D k schema
    (appendRecord schema (heap state) (W 0) [W 0] j (count schema (heap state) (W 0)) (W 0)) false
    (push (fun _ _=>true) persistent key dd (decode (makeHandle schema (W 0) (count schema (heap state) (W 0)))))
    scratch).
  { apply append_store_persistent with (mt:=fun _=>true) (ex:=true) (qhash:=nullaryHash) (d:=d);
      try assumption.
    - apply nullary_eq_law with (key:=key); exact Unique.
    - apply nullary_record_frame.
    - apply nullary_key_frame.
    - apply nullary_new_record.
    - intros; reflexivity.
    - rewrite Width; reflexivity. }
  rewrite Empty in Updated; subst final; split; [exact Values|split; [reflexivity|exact Updated]].
Qed.
Theorem nullary_push_scratch A D k schema (key:A) p name fuel growth state persistent scratch on j d values final dd :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 ->
  NullaryStore A D k schema (heap state) on persistent scratch ->
  storeProbe schema (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
  NullaryStore A D k schema (heap final) on persistent (push (fun _ _=>true) scratch key dd (decode (makeHandle schema (W 1) (W 0)))).
Proof.
  intros Unique WF Width Rel Probe Lookup Run.
  pose proof Rel as [[Ctl Base] [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Match:RecordMatch A (fun _ _ _ _=>True) (fun _=>true) (heap state) (W 1) key).
  { intros i a _; split; [intro; apply Unique|intro; reflexivity]. }
  assert (Query:QueryKey (fun _ _ _ key=>key=W 0) (fun _=>true) (heap state) (W 1) true (W 0)).
  { intros i K Same; split; [intro; exact Same|intros; reflexivity]. }
  assert (Miss:find (fun _ _=>true) scratch key=None).
  { apply store_probe_miss with (s:=schema) (R:=fun _ _ _ _=>True) (hash:=fun _ _ _=>nullaryHash)
      (KP:=fun _ _ _ key=>key=W 0) (m:=heap state) (t:=W 1) (mt:=fun _=>true) (ex:=true) (q:=W 0)
      (qhash:=nullaryHash) (j:=j) (d:=d); try assumption; intros; reflexivity. }
  pose proof (nullary_missing_count A D k schema (heap state) (W 1) scratch key Unique Scratch Miss) as Empty.
  destruct (nullary_push_invoke p name fuel schema growth state (W 1) j values final WF Width Layout1 Empty Lookup Run)
    as [Values [Output Room]].
  assert (Updated:NullaryStore A D k schema
    (appendRecord schema (heap state) (W 1) [W 0] j (count schema (heap state) (W 1)) (W 0)) on
    persistent
    (push (fun _ _=>true) scratch key dd (decode (makeHandle schema (W 1) (count schema (heap state) (W 1)))))).
  { apply append_store_scratch with (mt:=fun _=>true) (ex:=true) (qhash:=nullaryHash) (d:=d);
      try assumption.
    - apply nullary_eq_law with (key:=key); exact Unique.
    - apply nullary_record_frame.
    - apply nullary_key_frame.
    - apply nullary_new_record.
    - intros; reflexivity.
    - rewrite Width; reflexivity. }
  rewrite Empty in Updated; subst final; split; [exact Values|split; [reflexivity|exact Updated]].
Qed.
Print Assumptions nullary_push_persistent.
Print Assumptions nullary_push_scratch.
End AguaLArenaNullaryPushLogical.
