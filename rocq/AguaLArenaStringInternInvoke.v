(** Full original string-name interning calls restore every caller local
    and return a recursively denoting name in a physically observed graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringSemanticPost AguaLArenaStringInternComplete.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringSemanticPost AguaLArenaStringInternComplete.
Unset Implicit Arguments.
Module AguaLArenaStringInternInvoke.
Local Opaque U W.
Theorem string_intern_invoke graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l on values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent -> WordBases (constructorSchema CStr) pb sb ->
  NameStringStore (heap state) on (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  lookup p name=Some (exactStringIntern hashName findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ StringPost graph parent (namePoolBytes (heap state) o l) value (heap final).
Proof.
  intros Obs Parent Bases Store Hash Eq Match Find Push Lookup Run.
  apply invoke_body with (fd:=exactStringIntern hashName findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (stringInternBody hashName findName pushName pb sb)
    (State (heap state) (localsInit [pre;o;l]))=Ok (r,last)) in Body.
  destruct (string_intern_semantic graph parent p fuel hashName findName matchName eqName pushName pb sb
    (State (heap state) (localsInit [pre;o;l])) on r last Obs Parent Bases Store Hash Eq Match Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.
Print Assumptions string_intern_invoke.
End AguaLArenaStringInternInvoke.
