(** Complete original word interning call, with exact returned protocol
    outcome and restoration of every caller local. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaWordAppend AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaSortInternCode AguaLArenaSortInternOutcome AguaLArenaSortInternBody.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaFindRenaming
  AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaSortInternCode AguaLArenaSortInternOutcome AguaLArenaSortInternBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternInvoke.
Local Opaque U W.
Theorem sort_intern_invoke kind schema col table p fuel name findName pushName pb sb state key values final on persistent scratch dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap state) on persistent scratch ->
  dd=levelHasParam table (heap state) key ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeLevelColumnPush schema col table) ->
  lookup p name=Some (exactSortIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  exists value,values=[value] /\ locals final=locals state /\
    SortInternOutcome kind schema col pb sb key dd (heap state) on persistent scratch value (heap final).
Proof.
  intros WF Width C R S Rel Derived Find Push Lookup Run; apply invoke_body with (fd:=exactSortIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (sortInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (sort_intern_body kind schema col table p fuel findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last dd WF Width C R S Rel Derived Find Push Body) as [value [Signal Post]].
  subst r; cbn [retVal] in Values; exists value; split; [exact Values|]; subst final; split; [reflexivity|exact Post].
Qed.
Print Assumptions sort_intern_invoke.
End AguaLArenaSortInternInvoke.
