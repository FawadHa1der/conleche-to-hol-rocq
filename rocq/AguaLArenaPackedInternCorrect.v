(** Complete original packed-pair interning refines the independent two-tier
    table model through actual lookup, append and successful growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode AguaLArenaPackedInternInvoke AguaLArenaPackedInternModel AguaLArenaWordInternModel.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode AguaLArenaPackedInternInvoke AguaLArenaPackedInternModel AguaLArenaWordInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternCorrect.
Local Opaque U W.
Theorem packed_intern_correct D kind schema p fuel name findName pushName pb sb state a b values final on persistent scratch dd :
  SchemaWF schema -> recordWidth schema=W 1 -> WordBases schema pb sb ->
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePackedPush schema) ->
  lookup p name=Some (exactPackedIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  U a<4294967296 /\ U b<4294967296 /\ locals final=locals state /\ exists value,values=[value] /\
    let '(h,persistent',scratch'):=packedInternModel D kind schema (a,b) dd on persistent scratch in
    decode value=h /\ PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) on persistent' scratch'.
Proof.
  intros WF Width Bases Rel Find Push Lookup Run.
  destruct (packed_intern_invoke D kind schema p fuel name findName pushName pb sb state a b values final on persistent scratch dd
    WF Width Rel Find Push Lookup Run) as [A [B [value [Values [Locals Outcome]]]]].
  split; [exact A|split; [exact B|]].
  exact (conj Locals (ex_intro _ value (conj Values
    (packed_intern_model D kind schema pb sb (a,b) dd (heap state) on persistent scratch value (heap final) Bases Rel Outcome)))).
Qed.
Print Assumptions packed_intern_correct.
End AguaLArenaPackedInternCorrect.
