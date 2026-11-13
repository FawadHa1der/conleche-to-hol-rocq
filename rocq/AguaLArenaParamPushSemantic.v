(** The actual parameter intern push instruction preserves the graph and full
    word store and assigns the index of the recursively denoting result. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshView AguaLArenaParamLevelObservation AguaLArenaParamSemanticPost AguaLArenaParamCallDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshView AguaLArenaParamLevelObservation AguaLArenaParamSemanticPost AguaLArenaParamCallDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamPushSemantic.
Local Opaque U W.
Theorem param_push_semantic N names graph p name fuel state named j d r final scratch base :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  names (locals state 0)=Some named ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord
    (heap state) scratch (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  locals state 5=j -> base=makeHandle (constructorSchema CParam) (levelTierWord scratch) (W 0) ->
  keyedProbe (slotArray (constructorSchema CParam)) (heap state) (levelTierWord scratch)
    (fnvWord (locals state 0)) (locals state 0)=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordPushCall name (levelTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ ParamPost N names graph named (add base (locals final 4)) (heap final).
Proof.
  intros Built Obs Name Store J Base Probe Lookup; cbn [wordPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [levelTierWord scratch;locals state 0;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (param_call_denotes_scratch N names graph p name fuel state (locals state 0) named j d values mid Built Obs Name Store Probe Lookup Call) as [i [Values [Locals Post]]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (ParamPost N names graph named (add base i) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
  - destruct (param_call_denotes_persistent N names graph p name fuel state (locals state 0) named j d values mid Built Obs Name Store Probe Lookup Call) as [i [Values [Locals Post]]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (ParamPost N names graph named (add base i) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
Qed.
Print Assumptions param_push_semantic.
End AguaLArenaParamPushSemantic.
