(** Actual intern_nstr calls preserve live string-record ranges, under the
    checked new component interval and the existing fully observed stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
Open Scope Z_scope.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringCompletePool AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaProtectedObservations AguaLArenaProtectedMemory.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringCompletePool AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaProtectedObservations AguaLArenaProtectedMemory.
Unset Implicit Arguments.
Module AguaLArenaStringInvokePool.
Local Opaque U W.
Theorem string_invoke_pool graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final :
  NameStores graph (heap state) -> NamePoolBounded(heap state) ->
  U o+U l<=U(poolTop(heap state)) -> NameDenotes graph pre parent -> WordBases (constructorSchema CStr) pb sb ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  lookup p name=Some (exactStringIntern hashName findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ NamePoolBounded(heap final).
Proof.
  intros All Bounds Fresh Parent Bases Hash Eq Match Find Push Lookup Run.
  apply invoke_body with (fd:=exactStringIntern hashName findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (stringInternBody hashName findName pushName pb sb)
    (State (heap state) (localsInit [pre;o;l]))=Ok (r,last)) in Body.
  destruct (string_complete_pool graph parent p fuel hashName findName matchName eqName pushName pb sb
    (State (heap state) (localsInit [pre;o;l])) (nameScratchOpen graph) r last All Bounds Fresh Parent Bases eq_refl Hash Eq Match Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.
Print Assumptions string_invoke_pool.
End AguaLArenaStringInvokePool.
