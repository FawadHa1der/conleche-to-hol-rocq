(** Complete actual reader/column/append/growth calls with exact caller
    restoration and a computed derived value for both storage tiers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead AguaLArenaColumnWordPushCode AguaLArenaColumnWordRelation AguaLStage AguaLArenaLevelColumnPushBody.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead AguaLArenaColumnWordPushCode AguaLArenaColumnWordRelation AguaLStage AguaLArenaLevelColumnPushBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnPushInvoke.
Definition completeLevelColumnPush schema col table := exactColumnWordPush
  (recordArray schema) (slotArray schema) (countAddress schema) col (levelColumnRead table)
  (mapS (lvF 8) (growCode (slotArray schema) ExactWord)).
Local Opaque U W add mul sub.
Theorem level_column_push_persistent p name fuel kind schema col table s key j d values final persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush schema col table) ->
  invoke p (exec p fuel) name [W 0;key;j] s=Ok (values,final) ->
  values=[count schema (heap s) (W 0)] /\ locals final=locals s /\
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap final) false (push eqb persistent key (levelHasParam table (heap s) key) (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width C R S Rel Probe Lookup Run; apply invoke_body with (fd:=completeLevelColumnPush schema col table) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (Seq (levelColumnRead table)
    (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
      (mapS (lvF 8) (growCode (slotArray schema) ExactWord)))) (State (heap s) (localsInit [W 0;key;j]))=Ok (r,last)) in Body.
  destruct (level_column_push_body_persistent p fuel kind schema col table (State (heap s) (localsInit [W 0;key;j])) r last
    persistent scratch d WF Width C R S eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Print Assumptions level_column_push_persistent.
Theorem level_column_push_scratch p name fuel kind schema col table s key j d values final on persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush schema col table) ->
  invoke p (exec p fuel) name [W 1;key;j] s=Ok (values,final) ->
  values=[count schema (heap s) (W 1)] /\ locals final=locals s /\
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap final) on persistent (push eqb scratch key (levelHasParam table (heap s) key) (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width C R S Rel Probe Lookup Run; apply invoke_body with (fd:=completeLevelColumnPush schema col table) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (Seq (levelColumnRead table)
    (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
      (mapS (lvF 8) (growCode (slotArray schema) ExactWord)))) (State (heap s) (localsInit [W 1;key;j]))=Ok (r,last)) in Body.
  destruct (level_column_push_body_scratch p fuel kind schema col table (State (heap s) (localsInit [W 1;key;j])) r last
    on persistent scratch d WF Width C R S eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Print Assumptions level_column_push_scratch.
End AguaLArenaLevelColumnPushInvoke.
