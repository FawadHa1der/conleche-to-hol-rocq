(** All three actual name interns consume and return exact Syntax names
    read directly from the physical heap, retaining the shared store invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameStorePost AguaLArenaAnonAllInternInvoke AguaLArenaWordInternModel AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberAllInternInvoke AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringAllInternInvoke AguaLArenaNameStores AguaLArenaNameAllInternSyntax AguaLArenaNameMemorySyntax.
Import ListNotations Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameStorePost AguaLArenaAnonAllInternInvoke AguaLArenaWordInternModel AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberAllInternInvoke AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringAllInternInvoke AguaLArenaNameStores AguaLArenaNameAllInternSyntax AguaLArenaNameMemorySyntax.
Unset Implicit Arguments.
Module AguaLArenaNameMemoryInternSyntax.
Theorem anon_memory_intern_syntax graph p fuel name findName pushName growth state values final :
  NameStores graph (heap state) ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameStores graph' (heap final) /\
    denoteMemorySyntaxName (heap final) 1 value=Some Syntax.NAnon.
Proof.
  intros All Find Push Lookup Run.
  destruct (anon_all_intern_syntax graph p fuel name findName pushName growth state values final
    All Find Push Lookup Run) as [Locals [value [graph' [Values [Views [Stores Eval]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Stores|].
  rewrite (name_memory_syntax_readback graph' (heap final) _ value Stores); exact Eval.
Qed.
Print Assumptions anon_memory_intern_syntax.
Theorem number_memory_intern_syntax graph parent parentFuel p fuel name findName pushName pb sb state pre num values final :
  NameStores graph (heap state) -> denoteMemorySyntaxName (heap state) parentFuel pre=Some parent ->
  WordBases (constructorSchema CNum) pb sb ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameStores graph' (heap final) /\
    denoteMemorySyntaxName (heap final) (Datatypes.S (nameDepth (syntaxToName parent))) value=Some (Syntax.NNum parent (Z.to_nat (U num))).
Proof.
  intros All Parent Bases Find Push Lookup Run.
  pose proof (name_memory_syntax_sound graph (heap state) parentFuel pre parent All Parent) as ParentD.
  destruct (number_all_intern_syntax graph parent p fuel name findName pushName pb sb state pre num values final
    All ParentD Bases Find Push Lookup Run) as [Locals [value [graph' [Values [Views [Stores Eval]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Stores|].
  rewrite (name_memory_syntax_readback graph' (heap final) _ value Stores); exact Eval.
Qed.
Print Assumptions number_memory_intern_syntax.
Theorem string_memory_intern_syntax graph parent parentFuel p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final :
  NameStores graph (heap state) -> denoteMemorySyntaxName (heap state) parentFuel pre=Some parent ->
  WordBases (constructorSchema CStr) pb sb ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  lookup p name=Some (exactStringIntern hashName findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameStores graph' (heap final) /\
    denoteMemorySyntaxName (heap final) (Datatypes.S (nameDepth (syntaxToName parent))) value=Some (Syntax.NStr parent (namePoolBytes (heap state) o l)).
Proof.
  intros All Parent Bases Hash Eq Match Find Push Lookup Run.
  pose proof (name_memory_syntax_sound graph (heap state) parentFuel pre parent All Parent) as ParentD.
  destruct (string_all_intern_syntax graph parent p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final
    All ParentD Bases Hash Eq Match Find Push Lookup Run) as [Locals [value [graph' [Values [Views [Stores Eval]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Stores|].
  rewrite (name_memory_syntax_readback graph' (heap final) _ value Stores); exact Eval.
Qed.
Print Assumptions string_memory_intern_syntax.
End AguaLArenaNameMemoryInternSyntax.
