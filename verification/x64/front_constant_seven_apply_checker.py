#!/usr/bin/env python3
"""Enhance actual constant semantics with preservation of all seven earlier stores."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Actual apply_expr executes its original freshness, dispatch, constant
    construction and ID insertion; source-ID meanings use concrete memory. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaHandle AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLiteralPoolBounded
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload AguaLFrontNatIds AguaLFrontExprTable
 AguaLFrontFullMemoryExprTable AguaLFrontFullMemoryExprFrame AguaLFrontFullMemoryExprPut
 AguaLFrontExprConstAccepted AguaLFrontExprIdFrame AguaLFrontExprIdListFrame AguaLFrontExprIdObserved AguaLFrontExprIdResources
 AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame
 AguaCheckerSourceProgram AguaCheckerFrontExpression AguaCheckerFrontExprIdEffects AguaCheckerFrontExprPut
 AguaCheckerFrontConstantCallFrame AguaCheckerFrontConstantSevenSource AguaLFrontTripleExprStores.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaHandle AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLiteralPoolBounded
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload AguaLFrontNatIds AguaLFrontExprTable
 AguaLFrontFullMemoryExprTable AguaLFrontFullMemoryExprFrame AguaLFrontFullMemoryExprPut
 AguaLFrontExprConstAccepted AguaLFrontExprIdFrame AguaLFrontExprIdListFrame AguaLFrontExprIdObserved AguaLFrontExprIdResources
 AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame.
Import AguaLFrontTripleExprStores.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_const_seven_source names levels lists graph fuel s index a b c indexId nameId ids returned final nameHandles nameValues levelHandles levelValues exprHandles exprValues:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->FrontNameTable(heap s)nameHandles nameValues->
 FrontLevelTable levels(heap s)levelHandles levelValues->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 TripleExprStores graph(heap s)->LiteralPoolBounded(heap s)->ExprObserved graph(heap s)->ConstExprStore graph(heap s)->
 FrontFullMemoryExprTable levels graph(heap s)exprHandles exprValues->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->NaturalValue index indexId->NaturalValue a nameId->ListPointer(heap s)b ids->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[W 15;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\wordId index=indexId /\table_bound exprValues indexId=false /\
 PoolOK(heap final) /\NameLevelState names levels(heap final) /\NamePoolBounded(heap final) /\
 FrontNameTable(heap final)nameHandles nameValues /\FrontLevelTable levels(heap final)levelHandles levelValues /\
 UniverseListPoolBounded(heap final) /\LiteralPoolBounded(heap final) /\
 exists lists' graph' value name us,
 UniverseListColumns(heap final)(universeListsOpen lists')(persistentUniverseLists lists')(scratchUniverseLists lists') /\
 UniverseListsObserved lists'(heap final) /\UniverseListViewsExtend lists lists' /\
 TripleExprStores graph'(heap final) /\ExprObserved graph'(heap final) /\ConstExprStore graph'(heap final) /\ExprViewsExtend graph graph' /\
 table_get nameValues nameId=Some name /\table_get_list levelValues ids=Some us /\
 FrontFullMemoryExprTable levels graph'(heap final)((indexId,value)::exprHandles)((indexId,Syntax.EConst name us)::exprValues).
Proof.
 intros Pool Bounds State Names Levels ListBounds Lists Stores LitBounds Observed Store Expressions Size IndexNatural Natural Pointer Run.
 pose proof(@invoke_locals AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[W 15;index;a;b;c]s returned final Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 destruct(checker_apply_expr_accepted fuel s(W 15)index a b c returned final Run)
 as(Returned & IndexAllowed & FreshRun & nodeValues & built & putValues & NodeRun & Fit & PutRun).
 assert(Index:wordId index=indexId)by(exact(IndexNatural IndexAllowed)).
 pose proof Expressions as[oldNF[oldLF Old]].
 destruct(front_expr_table_fresh _ _ _ graph AguaCheckerSourceProgram fuel "expr_fresh" "esp_find"s index[W 0]s exprHandles exprValues
 checker_expr_fresh_lookup checker_esp_find_lookup Old FreshRun)as(_ & _ & Fresh);rewrite Index in Fresh.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ NodeRun)|].
 destruct(expr_node_const_accepted AguaCheckerSourceProgram fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str"
 s a b c nodeValues built checker_expr_node_lookup NodeRun)as(constValues & Constant & Projection).
 rewrite Projection in Fit;cbn[hd]in Fit.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Constant)|].
 destruct(checker_node_const_seven_source names levels lists graph fuel s a b nameId ids constValues built nameHandles nameValues levelHandles levelValues
 Pool Bounds State Names Levels ListBounds Lists Stores LitBounds Observed Store Size Natural Pointer Constant Fit)
 as(BuiltLocals & PoolB & StateB & BoundsB & LevelsB & ListBoundsB & LitBoundsB & lists' & graph' & value & name & us & nf & lf & Values & ListsB & ListObservedB & ListExtend & StoresB & ObservedB & StoreB & ExprExtend & NameGet & ListGet & MeaningB).
 pose proof(checker_node_const_call_frame fuel s a b constValues built Pool Constant)as CallFrame.
 assert(NamesB:FrontNameTable(heap built)nameHandles nameValues).
 { exact(constant_call_name_table names levels _ _ nameHandles nameValues CallFrame State StateB Names). }
 assert(ExpressionsB:FrontFullMemoryExprTable levels graph'(heap built)exprHandles exprValues).
 { exact(full_memory_expr_table_frame names levels lists lists' graph graph' _ _ exprHandles exprValues
 (state_names _ _ _ State)(state_names _ _ _ StateB)(universe_list_store_observed lists _ (proj1 Lists))ListObservedB ListExtend ExprExtend
 (constant_call_expr_frame _ _ CallFrame)Expressions). }
 rewrite Projection,Values in PutRun;cbn[hd]in PutRun.
 rewrite Values in Fit;cbn[hd]in Fit.
 destruct(checker_front_expr_id_frame "expr_put"(Datatypes.S(Datatypes.S fuel))[index;value]built putValues final ltac:(vm_compute;tauto)PutRun)as[PutLocals Frame].
 destruct(front_full_memory_expr_put names levels lists' graph' AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel))"expr_put" "esp_find" "esp_put"
 built index value(Syntax.EConst name us)nf lf putValues final exprHandles exprValues checker_expr_put_lookup checker_esp_find_lookup checker_esp_put_complete_lookup
 Frame StateB ListsB ExpressionsB(full_memory_expr_readback levels graph' _ nf lf 1 value _ ObservedB MeaningB)Fit PutRun)as(_ & _ & ExpressionFinal).
 rewrite Index in ExpressionFinal.
 split;[exact Returned|split;[exact Locals|split;[exact Index|split;[exact Fresh|split]]]].
 - exact(expr_id_pool_ok _ _ Frame PoolB).
 - split;[exact(front_expr_id_shared_state names levels _ _ Frame StateB)|split;[exact(expr_id_name_bounded _ _ Frame BoundsB)|split]].
   + exact(expr_id_name_table names levels _ _ nameHandles nameValues Frame StateB NamesB).
   + split;[exact(expr_id_level_table names levels _ _ levelHandles levelValues Frame StateB LevelsB)|split;[exact(expr_id_list_bounded _ _ Frame ListBoundsB)|split]].
     * exact(expr_id_literal_bounded _ _ Frame LitBoundsB).
     * exists lists',graph',value,name,us;pose proof(expr_id_list_columns _ _ _ _ _ Frame ListsB)as ListsFinal.
       exact(conj ListsFinal(conj(universe_list_store_observed lists' _ (proj1 ListsFinal))(conj ListExtend
       (conj(triple_stores_id graph' _ _ StoresB Frame)(conj(expr_id_observed graph' _ _ Frame ObservedB)(conj(expr_id_const_store graph' _ _ Frame StoreB)
       (conj ExprExtend(conj NameGet(conj ListGet ExpressionFinal))))))))).
Qed.
Print Assumptions checker_apply_const_seven_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontConstantSevenApply.v').write_text(TEXT)
 print('Generated AguaCheckerFrontConstantSevenApply.v.')
if __name__=='__main__':main()
