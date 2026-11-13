(** Full original numeric-name interning calls restore every caller local
    and return a recursively denoting name in a physically observed graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberSemanticPost AguaLArenaNumberInternSemantic.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberSemanticPost AguaLArenaNumberInternSemantic.
Unset Implicit Arguments.
Module AguaLArenaNumberInternInvoke.
Local Opaque U W.
Theorem number_intern_invoke graph parent p fuel name findName pushName pb sb state pre num on values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent -> WordBases (constructorSchema CNum) pb sb ->
  NameNumberStore (heap state) on (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ NumberPost graph parent num value (heap final).
Proof.
  intros Obs Parent Bases Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactNumberIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (numberInternBody findName pushName pb sb)
    (State (heap state) (localsInit [pre;num]))=Ok (r,last)) in Body.
  destruct (number_intern_semantic graph parent p fuel findName pushName pb sb
    (State (heap state) (localsInit [pre;num])) on r last Obs Parent Bases Store Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.
Print Assumptions number_intern_invoke.
End AguaLArenaNumberInternInvoke.
