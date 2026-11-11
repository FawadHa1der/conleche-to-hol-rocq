(** Complete original packed-pair interning call, with exact returned protocol
    outcome and restoration of every caller local. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode AguaLArenaPackedInternOutcome AguaLArenaPackedInternBody.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaFindRenaming
  AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode AguaLArenaPackedInternOutcome AguaLArenaPackedInternBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternInvoke.
Local Opaque U W.
Theorem packed_intern_invoke D kind schema p fuel name findName pushName pb sb state a b values final on persistent scratch dd :
  SchemaWF schema -> recordWidth schema=W 1 -> PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePackedPush schema) ->
  lookup p name=Some (exactPackedIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  U a<4294967296 /\ U b<4294967296 /\ exists value,values=[value] /\ locals final=locals state /\
    PackedInternOutcome D kind schema pb sb (a,b) dd (heap state) on persistent scratch value (heap final).
Proof.
  intros WF Width Rel Find Push Lookup Run; apply invoke_body with (fd:=exactPackedIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (packedInternBody findName pushName pb sb)
    (State (heap state) (localsInit [a;b]))=Ok (r,last)) in Body.
  destruct (packed_intern_body D kind schema p fuel findName pushName pb sb (State (heap state) (localsInit [a;b]))
    on persistent scratch r last dd WF Width Rel Find Push Body) as [A [B [value [Signal Post]]]].
  subst r; cbn [retVal] in Values; split; [exact A|split; [exact B|]]; exists value; split; [exact Values|]; subst final; split; [reflexivity|exact Post].
Qed.
Print Assumptions packed_intern_invoke.
End AguaLArenaPackedInternInvoke.
