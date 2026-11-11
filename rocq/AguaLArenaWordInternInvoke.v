(** Complete original word interning call, with exact returned protocol
    outcome and restoration of every caller local. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaWordAppend AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternOutcome AguaLArenaWordInternBody.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaFindRenaming
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternOutcome AguaLArenaWordInternBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternInvoke.
Local Opaque U W.
Theorem word_intern_invoke D kind schema p fuel name findName pushName pb sb state key values final on persistent scratch dd :
  SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeWordPush schema) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  exists value,values=[value] /\ locals final=locals state /\
    WordInternOutcome D kind schema pb sb key dd (heap state) on persistent scratch value (heap final).
Proof.
  intros WF Width Rel Find Push Lookup Run; apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (word_intern_body D kind schema p fuel findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last dd WF Width Rel Find Push Body) as [value [Signal Post]].
  subst r; cbn [retVal] in Values; exists value; split; [exact Values|]; subst final; split; [reflexivity|exact Post].
Qed.
Print Assumptions word_intern_invoke.
End AguaLArenaWordInternInvoke.
