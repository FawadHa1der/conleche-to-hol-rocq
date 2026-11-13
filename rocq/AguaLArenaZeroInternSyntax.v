(** Complete actual zero interning yields exactly the checker's LZero,
    with finite evaluation and its physical zero hasParam metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaZeroSemanticPost AguaLArenaZeroInternInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaZeroSemanticPost AguaLArenaZeroInternInvoke.
Unset Implicit Arguments.
Module AguaLArenaZeroInternSyntax.
Theorem zero_intern_syntax names graph p fuel name findName pushName growth state on values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelObserved graph' (heap final) /\
    NullaryStore unit word LevelKind (constructorSchema CZero) (heap final) (levelScratchOpen graph')
      (zeroRows (persistentLevels graph')) (zeroRows (scratchLevels graph')) /\
    denoteSyntaxLevel names graph' 1 value=Some Syntax.LZero /\
    levelHasParam arenaTagTable (heap final) value=W 0.
Proof.
  intros Built Obs Store Find Push Lookup Run.
  destruct (zero_intern_invoke Syntax.Name names graph p fuel name findName pushName growth state on values final
    Built Obs Store Find Push Lookup Run) as [Locals [value [Values [graph' [Views [Built' [Obs' [Store' D]]]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Built'|]; split; [exact Obs'|]; split; [exact Store'|]; split.
  - assert (Eval:denoteLevel Syntax.Name names graph' 1 value=Some TreeZero).
    { apply denote_level_complete; [exact D|apply Nat.le_refl]. }
    unfold denoteSyntaxLevel; rewrite Eval; reflexivity.
  - exact (constructed_level_hasparam Syntax.Name names graph' (heap final) value TreeZero Built' Obs' D).
Qed.
Print Assumptions zero_intern_syntax.
End AguaLArenaZeroInternSyntax.
