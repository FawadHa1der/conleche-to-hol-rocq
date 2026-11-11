(** Complete original one-word interning refines the independent two-tier
    table model through actual lookup, append and successful growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaWordAppend AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternInvoke AguaLArenaWordInternModel.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaWordAppend AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternInvoke AguaLArenaWordInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternCorrect.
Local Opaque U W.
Theorem word_intern_correct D kind schema p fuel name findName pushName pb sb state key values final on persistent scratch dd :
  SchemaWF schema -> recordWidth schema=W 1 -> WordBases schema pb sb ->
  WordStore D kind schema fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeWordPush schema) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\
    let '(h,persistent',scratch'):=wordInternModel D kind schema key dd on persistent scratch in
    decode value=h /\ WordStore D kind schema fnvWord (heap final) on persistent' scratch'.
Proof.
  intros WF Width Bases Rel Find Push Lookup Run.
  destruct (word_intern_invoke D kind schema p fuel name findName pushName pb sb state key values final on persistent scratch dd
    WF Width Rel Find Push Lookup Run) as [value [Values [Locals Outcome]]].
  exact (conj Locals (ex_intro _ value (conj Values
    (word_intern_model D kind schema pb sb key dd (heap state) on persistent scratch value (heap final) Bases Rel Outcome)))).
Qed.
Print Assumptions word_intern_correct.
End AguaLArenaWordInternCorrect.
