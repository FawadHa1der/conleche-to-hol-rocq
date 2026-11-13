(** Complete actual parameter interning yields exactly the checker's LParam,
    with finite evaluation and its physical parameter hasParam metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaParamSemanticPost AguaLArenaParamInternInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaParamSemanticPost AguaLArenaParamInternInvoke.
Unset Implicit Arguments.
Module AguaLArenaParamInternSyntax.
Theorem param_intern_syntax names graph p fuel name findName pushName pb sb state key named on values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  names key=Some named -> WordBases (constructorSchema CParam) pb sb ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelObserved graph' (heap final) /\
    WordStore word LevelKind (constructorSchema CParam) fnvWord (heap final) (levelScratchOpen graph')
      (paramRows (persistentLevels graph')) (paramRows (scratchLevels graph')) /\
    denoteSyntaxLevel names graph' 1 value=Some (Syntax.LParam named) /\
    levelHasParam arenaTagTable (heap final) value=W 1.
Proof.
  intros Built Obs Name Bases Store Find Push Lookup Run.
  destruct (param_intern_invoke Syntax.Name names graph p fuel name findName pushName pb sb state key named on values final
    Built Obs Name Bases Store Find Push Lookup Run) as [Locals [value [Values [graph' [Views [Built' [Obs' [Store' D]]]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Built'|]; split; [exact Obs'|]; split; [exact Store'|]; split.
  - assert (Eval:denoteLevel Syntax.Name names graph' 1 value=Some (TreeParam named)).
    { apply denote_level_complete; [exact D|apply Nat.le_refl]. }
    unfold denoteSyntaxLevel; rewrite Eval; reflexivity.
  - exact (constructed_level_hasparam Syntax.Name names graph' (heap final) value (TreeParam named) Built' Obs' D).
Qed.
Print Assumptions param_intern_syntax.
End AguaLArenaParamInternSyntax.
