(** Complete actual anonymous-name interning returns exactly NAnon under
    defined finite decoding and retains physical name/POOL observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation
  AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaAnonSemanticPost AguaLArenaAnonInternInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation
  AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaAnonSemanticPost AguaLArenaAnonInternInvoke.
Unset Implicit Arguments.
Module AguaLArenaAnonInternSyntax.
Theorem anon_intern_syntax graph p fuel name findName pushName growth state on values final :
  NameObserved graph (heap state) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap state) on
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameObserved graph' (heap final) /\
    NullaryStore unit word NameKind (constructorSchema CAnon) (heap final) (nameScratchOpen graph')
      (anonRows (persistentNames graph')) (anonRows (scratchNames graph')) /\
    denoteSyntaxName graph' 1 value=Some Syntax.NAnon.
Proof.
  intros Obs Store Find Push Lookup Run.
  destruct (anon_intern_invoke graph p fuel name findName pushName growth state on values final
    Obs Store Find Push Lookup Run) as [Locals [value [Values [graph' [Views [Obs' [Store' D]]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Obs'|]; split; [exact Store'|].
  apply syntax_name_complete; [exact D|apply Nat.le_refl].
Qed.
Print Assumptions anon_intern_syntax.
End AguaLArenaAnonInternSyntax.
