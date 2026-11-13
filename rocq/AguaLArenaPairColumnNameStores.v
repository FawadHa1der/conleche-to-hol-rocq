(** Actual word-record pushes with derived level metadata preserve all name
    stores, including optional growth. Successor is the concrete instance. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaAppend AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaNameStores AguaLArenaNameArrayObservation AguaLArenaNameColumnFrame AguaLArenaPackKey AguaLArenaBinaryLevelObservation.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaAppend AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaNameStores AguaLArenaNameArrayObservation AguaLArenaNameColumnFrame AguaLArenaPackKey AguaLArenaBinaryLevelObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairColumnNameStores.
Local Opaque U W.
Theorem pair_column_call_names c col graph p name fuel table s tier a b j d values final :
  c<>CAnon -> c<>CStr -> c<>CNum -> recordWidth (constructorSchema c)=W 1 ->
  col<>1%nat -> col<>recordArray (constructorSchema c) -> col<>slotArray (constructorSchema c) ->
  ~NameArray col -> ~NameArray (slotArray (constructorSchema c)) ->
  U tier<2 -> NameStores graph (heap s) -> TierLayout (constructorSchema c) (heap s) tier ->
  keyedProbe (slotArray (constructorSchema c)) (heap s) tier (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema c) col table) ->
  invoke p (exec p fuel) name [tier;a;b;j] s=Ok (values,final) -> NameStores graph (heap final).
Proof.
  intros A S N Width C R Sl Column Slot Tier All Layout Probe Lookup Run.
  destruct (pair_column_call_frame p name fuel (constructorSchema c) col table s tier a b j d values final
    (constructor_schema_wf c) Width C R Sl Tier Layout Probe Lookup Run) as [Bound Frame].
  apply name_stores_array_frame with
    (m:=appendRecord (constructorSchema c) (heap s) tier [packKey a b] j (count (constructorSchema c) (heap s) tier) (packKey a b)).
  - intros x Live; apply Frame.
    + intro E; apply Column; rewrite <-E; exact Live.
    + intro E; apply Slot; rewrite <-E; exact Live.
  - apply name_stores_append; assumption.
Qed.
Theorem binary_call_names graph imax p name fuel table s tier a b j d values final :
  U tier<2 -> NameStores graph (heap s) -> TierLayout (constructorSchema (binaryConstructor imax)) (heap s) tier ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap s) tier (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  invoke p (exec p fuel) name [tier;a;b;j] s=Ok (values,final) -> NameStores graph (heap final).
Proof.
  intros Tier All Layout Probe Lookup Run; apply pair_column_call_names with
    (c:=binaryConstructor imax) (col:=binaryColumn imax) (p:=p) (name:=name) (fuel:=fuel) (table:=table) (s:=s)
    (tier:=tier) (a:=a) (b:=b) (j:=j) (d:=d) (values:=values); try assumption;
    destruct imax; try discriminate; try reflexivity; unfold NameArray;
    cbn [binaryConstructor binaryColumn constructorSchema slotArray]; simpl; intuition discriminate.
Qed.
Print Assumptions pair_column_call_names.
Print Assumptions binary_call_names.
End AguaLArenaPairColumnNameStores.
