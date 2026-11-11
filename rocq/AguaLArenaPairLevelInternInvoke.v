(** Complete original packed-pair interning call, with exact returned protocol
    outcome and restoration of every caller local. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternOutcome AguaLArenaPairLevelInternBody.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaFindRenaming
  AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternOutcome AguaLArenaPairLevelInternBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairLevelInternInvoke.
Local Opaque U W.
Theorem pair_level_intern_invoke kind schema col table p fuel name findName pushName pb sb state a b values final on persistent scratch dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap state) on persistent scratch ->
  dd=pairHasParam table (heap state) a b ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePairColumnPush schema col table) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  U a<4294967296 /\ U b<4294967296 /\ exists value,values=[value] /\ locals final=locals state /\
    PairLevelInternOutcome kind schema col pb sb (a,b) dd (heap state) on persistent scratch value (heap final).
Proof.
  intros WF Width C R S Rel Derived Find Push Lookup Run; apply invoke_body with (fd:=exactPairLevelIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (pairLevelInternBody findName pushName pb sb)
    (State (heap state) (localsInit [a;b]))=Ok (r,last)) in Body.
  destruct (pair_level_intern_body kind schema col table p fuel findName pushName pb sb (State (heap state) (localsInit [a;b]))
    on persistent scratch r last dd WF Width C R S Rel Derived Find Push Body) as [A [B [value [Signal Post]]]].
  subst r; cbn [retVal] in Values; split; [exact A|split; [exact B|]]; exists value; split; [exact Values|]; subst final; split; [reflexivity|exact Post].
Qed.
Print Assumptions pair_level_intern_invoke.
End AguaLArenaPairLevelInternInvoke.
