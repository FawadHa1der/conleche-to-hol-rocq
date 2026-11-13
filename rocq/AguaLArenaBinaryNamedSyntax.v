(** Complete actual binary interning produces the checker's exact LMax/LIMax
    constructors, finite decoder results, exact metadata and reusable stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaLevelColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccInternSyntax AguaLArenaBinaryLevelObservation AguaLArenaBinaryFreshDenotation
  AguaLArenaBinarySemanticPost AguaLArenaBinaryInternInvoke AguaLArenaBinaryInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaBinaryCallNames AguaLArenaLevelNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaLevelColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccInternSyntax AguaLArenaBinaryLevelObservation AguaLArenaBinaryFreshDenotation
  AguaLArenaBinarySemanticPost AguaLArenaBinaryInternInvoke AguaLArenaBinaryInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaBinaryCallNames AguaLArenaLevelNames.
Unset Implicit Arguments.
Module AguaLArenaBinaryNamedSyntax.
Theorem binary_named_syntax names namesFuel graph imax p fuel name findName pushName pb sb state a b u v depthA depthB on values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  denoteSyntaxLevel (denoteMemorySyntaxName (heap state) namesFuel) graph depthA a=Some u -> denoteSyntaxLevel (denoteMemorySyntaxName (heap state) namesFuel) graph depthB b=Some v ->
  WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelObserved graph' (heap final) /\
    PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
      (heap final) (levelScratchOpen graph') (binaryRows (persistentLevels graph') imax) (binaryRows (scratchLevels graph') imax) /\
    denoteSyntaxLevel (denoteMemorySyntaxName (heap final) namesFuel) graph' (Datatypes.S (Nat.max (treeDepth Syntax.Name (syntaxToTree u)) (treeDepth Syntax.Name (syntaxToTree v)))) value=
      Some (binarySyntax imax u v) /\
    levelHasParam arenaTagTable (heap final) value=boolWord (syntaxHasParam u || syntaxHasParam v).
Proof.
  intros Names Built Obs ReadA ReadB Bases Store Find Push Lookup Run.
  destruct (binary_call_names_preserved names imax arenaTagTable p fuel name findName pushName pb sb state a b on _ _ values final
    Names Store Find Push Lookup Run) as [_ [Names' Reads]].
  destruct (binary_intern_syntax (denoteMemorySyntaxName (heap state) namesFuel) graph imax p fuel name findName pushName
    pb sb state a b u v depthA depthB on values final Built Obs ReadA ReadB Bases Store Find Push Lookup Run)
    as [Locals [value [graph' [Values [Views [Built' [Obs' [Store' [Eval Meta]]]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value,graph';
    split; [exact Values|]; split; [exact Views|]; split; [exact Built'|]; split; [exact Obs'|];
    split; [exact Store'|]; split; [|exact Meta].
  unfold denoteSyntaxLevel in *.
  rewrite (name_decoder_congruence Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel)
    (denoteMemorySyntaxName (heap state) namesFuel) graph'); [exact Eval|].
  intro h; unfold denoteMemorySyntaxName; rewrite Reads; reflexivity.
Qed.
Print Assumptions binary_named_syntax.
End AguaLArenaBinaryNamedSyntax.
