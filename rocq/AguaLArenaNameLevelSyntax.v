(** All three actual name interns consume and return exact Syntax names
    read directly from the physical heap, retaining the shared store invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameStorePost AguaLArenaAnonAllInternInvoke AguaLArenaWordInternModel AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberAllInternInvoke AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringAllInternInvoke AguaLArenaNameStores AguaLArenaNameAllInternSyntax AguaLArenaNameMemorySyntax AguaLArenaNameMemoryInternSyntax AguaLArenaLevelStores AguaLArenaAnonNameLevels AguaLArenaNumberNameLevels AguaLArenaStringNameLevels AguaLArenaLevelSyntax AguaLArenaNamedLevelExtension AguaLArenaLevelDenotation.
Import ListNotations Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameStorePost AguaLArenaAnonAllInternInvoke AguaLArenaWordInternModel AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberAllInternInvoke AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringAllInternInvoke AguaLArenaNameStores AguaLArenaNameAllInternSyntax AguaLArenaNameMemorySyntax AguaLArenaNameMemoryInternSyntax AguaLArenaLevelStores AguaLArenaAnonNameLevels AguaLArenaNumberNameLevels AguaLArenaStringNameLevels AguaLArenaLevelSyntax AguaLArenaNamedLevelExtension AguaLArenaLevelDenotation.
Unset Implicit Arguments.
Module AguaLArenaNameLevelSyntax.
Theorem anon_level_stores_syntax levels graph p fuel name findName pushName growth state values final :
  LevelStores levels (heap state) -> NameStores graph (heap state) ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok (values,final) ->
  locals final=locals state /\ LevelStores levels (heap final) /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameStores graph' (heap final) /\
    denoteMemorySyntaxName (heap final) 1 value=Some Syntax.NAnon.
Proof.
  intros Levels All Find Push Lookup Run.
  destruct (anon_name_level_intern levels graph p fuel name findName pushName growth state values final
    Levels All Find Push Lookup Run) as [_ [Levels' _]].
  destruct (anon_memory_intern_syntax graph p fuel name findName pushName growth state values final
    All Find Push Lookup Run) as [Locals Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions anon_level_stores_syntax.
Theorem number_level_stores_syntax levels graph parent parentFuel p fuel name findName pushName pb sb state pre num values final :
  LevelStores levels (heap state) -> NameStores graph (heap state) -> denoteMemorySyntaxName (heap state) parentFuel pre=Some parent ->
  WordBases (constructorSchema CNum) pb sb ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ LevelStores levels (heap final) /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameStores graph' (heap final) /\
    denoteMemorySyntaxName (heap final) (Datatypes.S (nameDepth (syntaxToName parent))) value=Some (Syntax.NNum parent (Z.to_nat (U num))).
Proof.
  intros Levels All Parent Bases Find Push Lookup Run.
  pose proof (name_memory_syntax_sound graph (heap state) parentFuel pre parent All Parent) as ParentD.
  destruct (number_name_level_intern levels graph (syntaxToName parent) p fuel name findName pushName pb sb state pre num values final
    Levels All ParentD Bases Find Push Lookup Run) as [_ [Levels' _]].
  destruct (number_memory_intern_syntax graph parent parentFuel p fuel name findName pushName pb sb state pre num values final
    All Parent Bases Find Push Lookup Run) as [Locals Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions number_level_stores_syntax.
Theorem string_level_stores_syntax levels graph parent parentFuel p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final :
  LevelStores levels (heap state) -> NameStores graph (heap state) -> denoteMemorySyntaxName (heap state) parentFuel pre=Some parent ->
  WordBases (constructorSchema CStr) pb sb ->
  lookup p hashName=Some exactLitHash -> lookup p eqName=Some exactLimbsEq ->
  lookup p matchName=Some (exactNameStringMatch eqName) -> lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  lookup p name=Some (exactStringIntern hashName findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ LevelStores levels (heap final) /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameStores graph' (heap final) /\
    denoteMemorySyntaxName (heap final) (Datatypes.S (nameDepth (syntaxToName parent))) value=Some (Syntax.NStr parent (namePoolBytes (heap state) o l)).
Proof.
  intros Levels All Parent Bases Hash Eq Match Find Push Lookup Run.
  pose proof (name_memory_syntax_sound graph (heap state) parentFuel pre parent All Parent) as ParentD.
  destruct (string_name_level_intern levels graph (syntaxToName parent) p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final
    Levels All ParentD Bases Hash Eq Match Find Push Lookup Run) as [_ [Levels' _]].
  destruct (string_memory_intern_syntax graph parent parentFuel p fuel name hashName findName matchName eqName pushName pb sb state pre o l values final
    All Parent Bases Hash Eq Match Find Push Lookup Run) as [Locals Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions string_level_stores_syntax.
Theorem name_level_syntax_preserved names names' m mf graph namesFuel levelFuel h tree :
  NameStores names m -> NameStores names' mf -> NameViewsExtend names names' ->
  denoteSyntaxLevel (denoteMemorySyntaxName m namesFuel) graph levelFuel h=Some tree ->
  denoteSyntaxLevel (denoteMemorySyntaxName mf namesFuel) graph levelFuel h=Some tree.
Proof.
  intros Before After Views E; unfold denoteSyntaxLevel in *.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m namesFuel) graph levelFuel h) as [a|] eqn:A; [|discriminate].
  assert (B:denoteLevel Syntax.Name (denoteMemorySyntaxName mf namesFuel) graph levelFuel h=Some a).
  { eapply (named_level_evaluation_extend Syntax.Name (denoteMemorySyntaxName m namesFuel)
      (denoteMemorySyntaxName mf namesFuel) graph); [|exact A].
    intros key name Read; exact (name_memory_syntax_extend names names' m mf namesFuel key name Before After Views Read). }
  rewrite B; exact E.
Qed.
Print Assumptions name_level_syntax_preserved.
End AguaLArenaNameLevelSyntax.
