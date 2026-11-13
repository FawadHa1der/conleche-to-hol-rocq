(** Actual word-record pushes with derived level metadata preserve all name
    stores, including optional growth. Successor is the concrete instance. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaAppend AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame
  AguaLArenaNameStores AguaLArenaNameArrayObservation AguaLArenaNameColumnFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaAppend AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame
  AguaLArenaNameStores AguaLArenaNameArrayObservation AguaLArenaNameColumnFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnNameStores.
Local Opaque U W.
Theorem level_column_call_names c col graph p name fuel table s tier key j d values final :
  c<>CAnon -> c<>CStr -> c<>CNum -> recordWidth (constructorSchema c)=W 1 ->
  col<>1%nat -> col<>recordArray (constructorSchema c) -> col<>slotArray (constructorSchema c) ->
  ~NameArray col -> ~NameArray (slotArray (constructorSchema c)) ->
  U tier<2 -> NameStores graph (heap s) -> TierLayout (constructorSchema c) (heap s) tier ->
  keyedProbe (slotArray (constructorSchema c)) (heap s) tier (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema c) col table) ->
  invoke p (exec p fuel) name [tier;key;j] s=Ok (values,final) -> NameStores graph (heap final).
Proof.
  intros A S N Width C R Sl Column Slot Tier All Layout Probe Lookup Run.
  destruct (level_column_call_frame p name fuel (constructorSchema c) col table s tier key j d values final
    (constructor_schema_wf c) Width C R Sl Tier Layout Probe Lookup Run) as [Bound Frame].
  apply name_stores_array_frame with
    (m:=appendRecord (constructorSchema c) (heap s) tier [key] j (count (constructorSchema c) (heap s) tier) key).
  - intros a Live; apply Frame.
    + intro E; apply Column; rewrite <-E; exact Live.
    + intro E; apply Slot; rewrite <-E; exact Live.
  - apply name_stores_append; assumption.
Qed.
Theorem succ_call_names graph p name fuel table s tier key j d values final :
  U tier<2 -> NameStores graph (heap s) -> TierLayout (constructorSchema CSucc) (heap s) tier ->
  keyedProbe 7 (heap s) tier (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  invoke p (exec p fuel) name [tier;key;j] s=Ok (values,final) -> NameStores graph (heap final).
Proof.
  intros Tier All Layout Probe Lookup Run; apply level_column_call_names with
    (c:=CSucc) (col:=55%nat) (p:=p) (name:=name) (fuel:=fuel) (table:=table) (s:=s)
    (tier:=tier) (key:=key) (j:=j) (d:=d) (values:=values); try assumption; try discriminate; try reflexivity;
    unfold NameArray; cbn [constructorSchema slotArray]; simpl; intuition discriminate.
Qed.
Print Assumptions level_column_call_names.
Print Assumptions succ_call_names.
End AguaLArenaLevelColumnNameStores.
