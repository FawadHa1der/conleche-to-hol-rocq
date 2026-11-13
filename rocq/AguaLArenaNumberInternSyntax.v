(** Complete actual numeric-name interning returns the exact Syntax.NNum
    under defined finite decoding, preserving physical name and POOL views. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberSemanticPost AguaLArenaNumberInternInvoke.
Import ListNotations Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberSemanticPost AguaLArenaNumberInternInvoke.
Unset Implicit Arguments.
Module AguaLArenaNumberInternSyntax.
Theorem number_intern_syntax graph parent p fuel name findName pushName pb sb state pre num on values final :
  NameObserved graph (heap state) -> NameDenotes graph pre (syntaxToName parent) ->
  WordBases (constructorSchema CNum) pb sb ->
  NameNumberStore (heap state) on (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameObserved graph' (heap final) /\
    NameNumberStore (heap final) (nameScratchOpen graph') (numRows (persistentNames graph')) (numRows (scratchNames graph')) /\
    denoteSyntaxName graph' (Datatypes.S (nameDepth (syntaxToName parent))) value=Some (Syntax.NNum parent (Z.to_nat (U num))).
Proof.
  intros Obs Parent Bases Store Find Push Lookup Run.
  destruct (number_intern_invoke graph (syntaxToName parent) p fuel name findName pushName pb sb state pre num on values final
    Obs Parent Bases Store Find Push Lookup Run) as [Locals [value [Values [graph' [Views [Obs' [Store' D]]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Obs'|]; split; [exact Store'|].
  apply syntax_name_complete; [exact D|apply Nat.le_refl].
Qed.
Print Assumptions number_intern_syntax.
End AguaLArenaNumberInternSyntax.
