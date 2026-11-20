#!/usr/bin/env python3
"""Connect actual sort application to concrete name/level readback and source tables."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Frontend Syntax AguaLFrontApplySortObserved
 AguaLArenaExprDenotation AguaLArenaExprPhysicalReadback AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback AguaLArenaExprSyntax
 AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaNameLevelState
 AguaLFrontLevelTable AguaLFrontLevelMeaning AguaLFrontExprTable AguaLFrontMemoryExprTable AguaLFrontSortMemoryFrame
 AguaLFrontTableFrame AguaLFrontDecodedIds AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload ScanTypes
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerSortIntern AguaCheckerKeyedFind AguaCheckerLevelColumnPush
 AguaCheckerFrontExpression AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerFrontExprIdEffects AguaCheckerFrontExprPut.
Import AguaLFrontApplySortObserved AguaLArenaExprDenotation AguaLArenaExprPhysicalReadback AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback AguaLArenaExprSyntax
 AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaNameLevelState
 AguaLFrontLevelTable AguaLFrontLevelMeaning AguaLFrontExprTable AguaLFrontMemoryExprTable AguaLFrontSortMemoryFrame
 AguaLFrontTableFrame AguaLFrontDecodedIds AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload ScanTypes.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_sort_observed graph fuel s index a b c returned final:
 ExprObserved graph(heap s)->
 WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun x=>x)fnvWord(heap s)(exprScratchOpen graph)
 (sortRows(persistentExprs graph))(sortRows(scratchExprs graph))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[W 9;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ index<>W 18446744073709551615 /\ a<>W 18446744073709551615 /\
 exists graph' key value getFuel,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram getFuel)"level_get"[a]s=Ok([key],s) /\ ExprObserved graph'(heap final) /\
 WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun x=>x)fnvWord(heap final)(exprScratchOpen graph')
 (sortRows(persistentExprs graph'))(sortRows(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(NodeSort key) /\
 exists putFuel built writeValues,ExtraConstructorFrame CSort 59(heap s)(heap built) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Observed Store Run;exact(apply_sort_observed graph AguaCheckerSourceData0000 AguaCheckerSourceProgram checkerFrontExprIdCalls
 fuel s index a b c returned final Observed Store checker_apply_expr_lookup checker_expr_fresh_lookup checker_esp_find_lookup
 checker_level_get_lookup checker_lsp_find_lookup checker_expr_node_lookup checker_intern_sort_complete_lookup
 checker_sort_find_keyed_lookup checker_sort_push_complete_lookup checker_front_expr_id_closed ltac:(vm_compute;reflexivity)Run).
Qed.
Theorem checker_apply_source_sort names levels lists graph fuel s i uIndex tag index a b c returned final handles levelHandles st:
 LineOutputWords(heap s)(LRExpr i(ERSort uIndex))tag index a b c->
 ExprObserved graph(heap s)->NameLevelState names levels(heap s)->
 WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun x=>x)fnvWord(heap s)(exprScratchOpen graph)
 (sortRows(persistentExprs graph))(sortRows(scratchExprs graph))->
 FrontLevelTable levels(heap s)levelHandles(st_levels st)->FrontMemoryExprTable levels lists graph(heap s)handles(st_exprs st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ exists graph' value st',
 applyLine st(LRExprSort i uIndex)=inr st' /\ NameLevelState names levels(heap final) /\ ExprObserved graph'(heap final) /\
 WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun x=>x)fnvWord(heap final)(exprScratchOpen graph')
 (sortRows(persistentExprs graph'))(sortRows(scratchExprs graph')) /\
 FrontMemoryExprTable levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 st_names st'=st_names st /\ st_levels st'=st_levels st /\ st_decls st'=st_decls st.
Proof.
 intros[SourceIndex[Tag SourceArgument]]Observed Shared Store Levels[nameFuel[levelFuel Table]]Run;subst tag.
 destruct(checker_apply_expr_accepted fuel s(W 9)index a b c returned final Run)as[_[_[Fresh Rest]]].
 destruct(front_expr_table_fresh(denoteMemorySyntaxName(heap s)nameFuel)
 (denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel)lists graph
 AguaCheckerSourceProgram fuel "expr_fresh" "esp_find"s index[W 0]s handles(st_exprs st)
 checker_expr_fresh_lookup checker_esp_find_lookup Table Fresh)as[_[_ Missing]].
 destruct(checker_apply_sort_observed graph(Datatypes.S fuel)s index a b c returned final Observed Store Run)
 as[Returned[Locals[Index[Argument[graph'[key[value[getFuel[Read[AfterObserved[AfterStore[Ext[View[putFuel[built[writeValues[BuiltFrame Written]]]]]]]]]]]]]]]]].
 assert(SI:wordId index=i)by exact(SourceIndex Index);assert(SA:wordId a=uIndex)by exact(SourceArgument Argument).
 destruct(front_level_table_get levels AguaCheckerSourceProgram getFuel "level_get" "lsp_find"s a[key]s levelHandles(st_levels st)
 checker_level_get_lookup checker_lsp_find_lookup Levels Read)as[_[found[u[Values[KeyFit[SourceLevel Meaning]]]]]].
 pose proof(f_equal(fun xs:list word=>hd(W 0)xs)Values)as Same;cbn[hd]in Same;subst found.
 destruct(checker_front_expr_id_frame "expr_put" putFuel[index;value]built writeValues final ltac:(vm_compute;tauto)Written)as[_ Frame].
 pose proof(sort_extra_name_level_state names levels _ _ BuiltFrame Shared)as BeforePutState.
 pose proof(front_expr_id_shared_state names levels _ _ Frame BeforePutState)as FinalState.
 destruct Meaning as[childNameFuel[childLevelFuel Child]].
 set(nextNameFuel:=Nat.max nameFuel childNameFuel);set(nextLevelFuel:=Nat.max levelFuel childLevelFuel).
 assert(NewMeaning:MemoryExprMeaning levels lists graph'(heap final)nextNameFuel nextLevelFuel value(ESort u)).
 { unfold MemoryExprMeaning,FrontExprMeaning;cbn[syntaxToExpr];eapply denotes_sort.
   - rewrite <- (expr_view_readback graph'(heap final)value AfterObserved);exact View.
   - exact(memory_level_fuel_frame names levels _ _ childNameFuel childLevelFuel nextNameFuel nextLevelFuel
     (state_names _ _ _ Shared)(state_names _ _ _ FinalState)(Nat.le_max_r _ _)(Nat.le_max_r _ _)key u Child). }
 destruct Table as[Physical Decoded].
 assert(BeforePut:FrontSourceTable 66(W 72)(MemoSchema 74(W 68))(heap built)handles).
 { apply front_table_frame_relation with(before:=heap s);[apply sort_extra_expr_table;exact BuiltFrame|exact Physical]. }
 destruct(checker_expr_source_put putFuel built index value writeValues final handles BeforePut
 (expr_meaning_fit _ _ _ _ _ _ NewMeaning)Written)as[_[_ Updated]].
 rewrite SI in Missing,Updated;rewrite SA in SourceLevel.
 split;[exact Returned|];split;[exact Locals|].
 exists graph',value,(mkStateD(st_names st)(st_levels st)((i,ESort u)::st_exprs st)(st_decls st)).
 split;[cbn[applyLine];rewrite Missing,SourceLevel;reflexivity|];split;[exact FinalState|];split;[exact AfterObserved|];split;[exact AfterStore|];split.
 - exists nextNameFuel,nextLevelFuel;split;[exact Updated|];apply decoded_ids_cons;[exact NewMeaning|].
   exact(memory_expr_decoded_extend names levels lists graph graph'(heap s)(heap final)nameFuel levelFuel nextNameFuel nextLevelFuel handles(st_exprs st)
   (state_names _ _ _ Shared)(state_names _ _ _ FinalState)Ext(Nat.le_max_l _ _)(Nat.le_max_l _ _)Decoded).
 - repeat split;reflexivity.
Qed.
Print Assumptions checker_apply_sort_observed.
Print Assumptions checker_apply_source_sort.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 header=(ROOT/'rocq/AguaLFrontApplySortObserved.v').read_text().split('Module AguaLFrontApplySortObserved.')[0]
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontSortArena.v').write_text(header+TEXT)
 print('Generated actual source sort application with defined concrete name/level readback and source table update.')
if __name__=='__main__':main()
