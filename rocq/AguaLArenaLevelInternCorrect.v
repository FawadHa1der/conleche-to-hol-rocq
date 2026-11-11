(** Complete original one-word interning refines the independent two-tier
    table model through actual lookup, append and successful growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaWordAppend AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaWordInternCode AguaLArenaLevelInternInvoke AguaLArenaLevelInternModel AguaLArenaWordInternModel.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaWordAppend AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaWordInternCode AguaLArenaLevelInternInvoke AguaLArenaLevelInternModel AguaLArenaWordInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelInternCorrect.
Local Opaque U W.
Theorem level_intern_correct kind schema col table p fuel name findName pushName pb sb state key values final on persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> WordBases schema pb sb ->
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeLevelColumnPush schema col table) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\
    let '(h,persistent',scratch'):=wordInternModel word kind schema key (levelHasParam table (heap state) key) on persistent scratch in
    decode value=h /\ WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap final) on persistent' scratch'.
Proof.
  intros WF Width C R S Bases Rel Find Push Lookup Run.
  destruct (level_intern_invoke kind schema col table p fuel name findName pushName pb sb state key values final on persistent scratch (levelHasParam table (heap state) key)
    WF Width C R S Rel eq_refl Find Push Lookup Run) as [value [Values [Locals Outcome]]].
  exact (conj Locals (ex_intro _ value (conj Values
    (level_intern_model kind schema col pb sb key (levelHasParam table (heap state) key) (heap state) on persistent scratch value (heap final) Bases Rel Outcome)))).
Qed.
Print Assumptions level_intern_correct.
End AguaLArenaLevelInternCorrect.
