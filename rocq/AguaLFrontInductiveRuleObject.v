(** Original ind_obj on a rule derives complete recursive workspace
    preservation from the real member calls and checked scalar layout. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLWordStoreFrame
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectEntry
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleTrace.
Import ListNotations X64Words AguaL AguaLStage AguaLWordStoreFrame
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectEntry
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleObject.
Theorem ind_rule_object_preserved p calls fuel name s start base returned final:
 lookup p name=Some exactIndObject->IndObjectLexicalLookups p->IndRuleLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RuleOwned(heap s)base->
 invoke p(exec p fuel)name[start;W 3;base]s=Ok(returned,final)->RulePreserved(heap s)(heap final)base.
Proof.
 intros Code Lexical Fields Safe Member Size Owned Run;apply invoke_body with(fd:=exactIndObject)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)indObjectBody(State(heap s)(localsInit[start;W 3;base]))=Ok(signal,last))in Body.
 destruct(ind_object_body p calls fuel(State(heap s)(localsInit[start;W 3;base]))signal last Lexical Safe Member Size Body)
 as[count[position[Trace _]]].
 subst final;exact(ind_rule_trace_preserved p _ true count signal last Fields Trace base eq_refl eq_refl Owned).
Qed.
End AguaLFrontInductiveRuleObject.
Print Assumptions AguaLFrontInductiveRuleObject.ind_rule_object_preserved.
