(** Exact original ind_obj rule invocation stores all parsed RuleRec fields.
    The source parser premise retains full strict validation and is composed
    with enclosing declarations in subsequent frontend refinement proofs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLWordStoreFrame AguaLFrontInputList
 ScanTypes ScanCursorResult ScanCursorRule AguaLFrontSourceNatListWords
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectEntry
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleSeen
 AguaLFrontInductiveRuleSourceEntry AguaLFrontInductiveRuleHydration AguaLFrontInductiveRuleObject.
Import ListNotations X64Words AguaL AguaLStage AguaLWordStoreFrame AguaLFrontInputList
 ScanTypes ScanCursorResult AguaLFrontSourceNatListWords
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectEntry
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleSeen
 AguaLFrontInductiveRuleSourceEntry AguaLFrontInductiveRuleHydration AguaLFrontInductiveRuleObject.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleHydrationEntry.
Local Opaque U W add.
Theorem ind_rule_object_hydration p calls fuel name s start base returned final record ending:
 lookup p name=Some exactIndObject->IndObjectLexicalLookups p->IndRuleLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RuleOwned(heap s)base->
 ScanCursorRule.scanRule(frontInput(heap s))start=Success record ending->
 invoke p(exec p fuel)name[W(Z.of_nat start);W 3;base]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RuleStored(heap final)base record/\
 RulePreserved(heap s)(heap final)base.
Proof.
 intros Code Lexical Fields Safe Member Size Owned Parsed Run.
 pose proof(ind_rule_object_preserved p calls fuel name s(W(Z.of_nat start))base returned final
 Code Lexical Fields Safe Member Size Owned Run)as Preserved.
 destruct(rule_source_entry _ _ _ _ Parsed)as[Start Source].
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(CursorRange:Z.of_nat(Datatypes.S start)<wordModulus)by lia.
 apply invoke_body with(fd:=exactIndObject)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)indObjectBody(State(heap s)(localsInit[W(Z.of_nat start);W 3;base]))=Ok(signal,last))in Body.
 destruct(ind_object_body p calls fuel(State(heap s)(localsInit[W(Z.of_nat start);W 3;base]))signal last Lexical Safe Member Size Body)
 as[count[position[Trace _]]].
 set(ready:=setLoc(setLoc(State(heap s)(localsInit[W(Z.of_nat start);W 3;base]))0
 (add(W(Z.of_nat start))(W 1)))3(W 1)).
 change(AguaLFrontInductiveObjectTrace.AguaLFrontInductiveObjectTrace.IndObjectTrace p ready true count signal last)in Trace.
 assert(Cursor:Z.to_nat(U(locals ready 0))=Datatypes.S start).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite natural_increment,U_W,Z.mod_small by lia;apply Nat2Z.id. }
 assert(SourceReady:AguaLFrontInductiveRuleSourceStep.AguaLFrontInductiveRuleSourceStep.ruleLoop
 (frontInput(heap ready))(Z.to_nat(U(locals ready 0)))true 0(mkRuleRec 0 0 0)=Some(record,ending)).
 { rewrite Cursor;exact Source. }
 destruct(ind_rule_trace_hydration p ready true count signal last Fields Trace base 0(mkRuleRec 0 0 0)record ending
 eq_refl eq_refl Owned(rule_seen_empty _ _ _)Size SourceReady)as[Signal Stored].
 subst signal final;cbn[retVal]in Returned;split;[exact Returned|split;[reflexivity|split;assumption]].
Qed.
End AguaLFrontInductiveRuleHydrationEntry.
Print Assumptions AguaLFrontInductiveRuleHydrationEntry.ind_rule_object_hydration.
