(** Complete actual reader/column/append/growth calls with exact caller
    restoration and a computed derived value for both storage tiers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaListsColumnCode AguaLArenaPairFind AguaLArenaPackKey AguaLArenaConstColumnRead AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedRelation AguaLStage AguaLArenaConstColumnPushBody AguaLArenaPackedColumnRenaming.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaListsColumnCode AguaLArenaPairFind AguaLArenaPackKey AguaLArenaConstColumnRead AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedRelation AguaLStage AguaLArenaConstColumnPushBody AguaLArenaPackedColumnRenaming.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaConstColumnPushInvoke.
Definition completeConstColumnPush schema col table := FunDecl 4 33 (Seq (constColumnRead table)
  (mapS constGrowthLocal (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema)
    (W (nodeCapacity schema)) col (mapS (lvF 10) (growCode (slotArray schema) ExactPair))))).
Local Opaque U W add mul sub.
Theorem const_column_push_persistent p name fuel kind schema col table s a b j d values final persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> U a<4294967296 -> U b<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completeConstColumnPush schema col table) ->
  invoke p (exec p fuel) name [W 0;a;b;j] s=Ok (values,final) ->
  values=[count schema (heap s) (W 0)] /\ locals final=locals s /\
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) false (push pairEq persistent (a,b) (listsHasParam table (heap s) b) (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width A B C R S Rel Probe Lookup Run; apply invoke_body with (fd:=completeConstColumnPush schema col table) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (Seq (constColumnRead table)
    (mapS constGrowthLocal (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) (W (nodeCapacity schema)) col
      (mapS (lvF 10) (growCode (slotArray schema) ExactPair))))) (State (heap s) (localsInit [W 0;a;b;j]))=Ok (r,last)) in Body.
  destruct (const_column_push_body_persistent p fuel kind schema (W (nodeCapacity schema)) col table (State (heap s) (localsInit [W 0;a;b;j])) r last
    persistent scratch d WF Width ltac:(unfold nodeCapacity; destruct (wideRecords schema); reflexivity) A B C R S eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Print Assumptions const_column_push_persistent.
Theorem const_column_push_scratch p name fuel kind schema col table s a b j d values final on persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> U a<4294967296 -> U b<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completeConstColumnPush schema col table) ->
  invoke p (exec p fuel) name [W 1;a;b;j] s=Ok (values,final) ->
  values=[count schema (heap s) (W 1)] /\ locals final=locals s /\
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) on persistent (push pairEq scratch (a,b) (listsHasParam table (heap s) b) (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width A B C R S Rel Probe Lookup Run; apply invoke_body with (fd:=completeConstColumnPush schema col table) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (Seq (constColumnRead table)
    (mapS constGrowthLocal (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) (W (nodeCapacity schema)) col
      (mapS (lvF 10) (growCode (slotArray schema) ExactPair))))) (State (heap s) (localsInit [W 1;a;b;j]))=Ok (r,last)) in Body.
  destruct (const_column_push_body_scratch p fuel kind schema (W (nodeCapacity schema)) col table (State (heap s) (localsInit [W 1;a;b;j])) r last
    on persistent scratch d WF Width ltac:(unfold nodeCapacity; destruct (wideRecords schema); reflexivity) A B C R S eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Print Assumptions const_column_push_scratch.
End AguaLArenaConstColumnPushInvoke.
