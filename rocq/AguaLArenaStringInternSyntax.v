(** Complete actual string-name interning returns the exact Syntax.NStr
    under defined finite decoding, preserving physical name and POOL views. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringSemanticPost AguaLArenaStringInternInvoke.
Import ListNotations Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringSemanticPost AguaLArenaStringInternInvoke.
Unset Implicit Arguments.
Module AguaLArenaStringInternSyntax.
Theorem string_intern_syntax graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l on values final :
  NameObserved graph (heap state) -> NameDenotes graph pre (syntaxToName parent) ->
  WordBases (constructorSchema CStr) pb sb ->
  NameStringStore (heap state) on (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  lookup p name=Some (exactStringIntern hashName findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameObserved graph' (heap final) /\
    NameStringStore (heap final) (nameScratchOpen graph') (strRows (persistentNames graph')) (strRows (scratchNames graph')) /\
    denoteSyntaxName graph' (Datatypes.S (nameDepth (syntaxToName parent))) value=Some (Syntax.NStr parent (namePoolBytes (heap state) o l)).
Proof.
  intros Obs Parent Bases Store Hash Eq Match Find Push Lookup Run.
  destruct (string_intern_invoke graph (syntaxToName parent) p fuel name hashName findName matchName eqName pushName pb sb state pre o l on values final
    Obs Parent Bases Store Hash Eq Match Find Push Lookup Run) as [Locals [value [Values [graph' [Views [Obs' [Store' D]]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Obs'|]; split; [exact Store'|].
  apply syntax_name_complete; [exact D|apply Nat.le_refl].
Qed.
Print Assumptions string_intern_syntax.
End AguaLArenaStringInternSyntax.
