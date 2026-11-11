(** Actual successful word-push calls preserve the store and restore all
    caller locals, including calls whose insertion triggers complete growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaWordAppend AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaWordPushCode AguaLArenaWordPushBody.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
  AguaLArenaWordAppend AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaWordPushCode AguaLArenaWordPushBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordPushInvoke.
Local Opaque U W add mul sub.
Definition completeWordPush schema := exactWordPush (recordArray schema) (slotArray schema) (countAddress schema)
  (mapS (lvF 4) (growCode (slotArray schema) ExactWord)).
Theorem word_push_persistent p name fuel D kind schema s key j d dd values final persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema fnvWord (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush schema) -> invoke p (exec p fuel) name [W 0;key;j] s=Ok (values,final) ->
  values=[count schema (heap s) (W 0)] /\ locals final=locals s /\ WordStore D kind schema fnvWord (heap final) false
    (push eqb persistent key dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width Rel Probe Lookup Run; apply invoke_body with (fd:=completeWordPush schema) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordPushBody (recordArray schema) (slotArray schema) (countAddress schema)
    (mapS (lvF 4) (growCode (slotArray schema) ExactWord))) (State (heap s) (localsInit [W 0;key;j]))=Ok (r,last)) in Body.
  destruct (word_push_body_persistent p fuel D kind schema (State (heap s) (localsInit [W 0;key;j])) r last
    persistent scratch d dd WF Width eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Theorem word_push_scratch p name fuel D kind schema s key j d dd values final on persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush schema) -> invoke p (exec p fuel) name [W 1;key;j] s=Ok (values,final) ->
  values=[count schema (heap s) (W 1)] /\ locals final=locals s /\ WordStore D kind schema fnvWord (heap final) on
    persistent (push eqb scratch key dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width Rel Probe Lookup Run; apply invoke_body with (fd:=completeWordPush schema) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordPushBody (recordArray schema) (slotArray schema) (countAddress schema)
    (mapS (lvF 4) (growCode (slotArray schema) ExactWord))) (State (heap s) (localsInit [W 1;key;j]))=Ok (r,last)) in Body.
  destruct (word_push_body_scratch p fuel D kind schema (State (heap s) (localsInit [W 1;key;j])) r last
    on persistent scratch d dd WF Width eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Print Assumptions word_push_persistent.
Print Assumptions word_push_scratch.
End AguaLArenaWordPushInvoke.
