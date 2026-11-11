(** Complete original packed-pair interning refines the independent two-tier
    table model through actual lookup, append and successful growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaConstColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaListsColumnCode AguaLArenaPackedInternCode AguaLArenaConstInternInvoke AguaLArenaConstInternModel AguaLArenaWordInternModel AguaLArenaPackedInternModel.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaConstColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaListsColumnCode AguaLArenaPackedInternCode AguaLArenaConstInternInvoke AguaLArenaConstInternModel AguaLArenaWordInternModel AguaLArenaPackedInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaConstInternCorrect.
Local Opaque U W.
Theorem const_intern_correct kind schema col table p fuel name findName pushName pb sb state a b values final on persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> WordBases schema pb sb ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completeConstColumnPush schema col table) ->
  lookup p name=Some (exactPackedIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  U a<4294967296 /\ U b<4294967296 /\ locals final=locals state /\ exists value,values=[value] /\
    let '(h,persistent',scratch'):=packedInternModel word kind schema (a,b) (listsHasParam table (heap state) b) on persistent scratch in
    decode value=h /\ PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) on persistent' scratch'.
Proof.
  intros WF Width C R S Bases Rel Find Push Lookup Run.
  destruct (const_intern_invoke kind schema col table p fuel name findName pushName pb sb state a b values final on persistent scratch (listsHasParam table (heap state) b)
    WF Width C R S Rel eq_refl Find Push Lookup Run) as [A [B [value [Values [Locals Outcome]]]]].
  split; [exact A|split; [exact B|]].
  exact (conj Locals (ex_intro _ value (conj Values
    (const_intern_model kind schema col pb sb (a,b) (listsHasParam table (heap state) b) (heap state) on persistent scratch value (heap final) Bases Rel Outcome)))).
Qed.
Print Assumptions const_intern_correct.
End AguaLArenaConstInternCorrect.
