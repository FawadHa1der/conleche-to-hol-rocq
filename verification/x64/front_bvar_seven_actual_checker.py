#!/usr/bin/env python3
"""Connect actual accepted bvar application and its ID write to concrete source readback."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLFrontTripleExprStores.
Import AguaLFrontTripleExprStores.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode
 AguaLArenaReadFrameStores AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaBvarCallObserved AguaLArenaBvarCallProtected AguaLArenaProtectedObservations AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprFresh
 AguaLFrontExprNodeCode AguaLFrontExprBvarAccepted AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode
 AguaLArenaReadFrameStores AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaBvarCallObserved AguaLArenaBvarCallProtected AguaLArenaProtectedObservations AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprFresh
 AguaLFrontExprNodeCode AguaLFrontExprBvarAccepted AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFrontApplyBvarSevenStores AguaLArenaExprDenotation AguaLArenaExprMemoryReadback
 AguaLFrontNatIds AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSourcePayloadNatural ScanTypes
 AguaCheckerSourceProgram AguaCheckerFrontExpression AguaCheckerFrontExprIdEffects AguaCheckerWordIntern AguaCheckerKeyedFind AguaCheckerWordPush.
Import AguaLFrontApplyBvarSevenStores AguaLArenaExprDenotation AguaLArenaExprMemoryReadback
 AguaLFrontNatIds AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSourcePayloadNatural ScanTypes.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_apply_bvar_seven_stores graph fuel s index a b c returned final:
 ExprObserved graph(heap s)->
 TripleExprStores graph(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[W 8;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ index<>W 18446744073709551615 /\ a<>W 18446744073709551615 /\
 exists graph' value,ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(NodeBvar a) /\
 exists putFuel built writeValues,ConstructorFrame CBVar(heap s)(heap built) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Observed Store Run.
 exact(apply_bvar_seven_stores graph AguaCheckerSourceProgram checkerFrontExprIdCalls fuel s index a b c returned final
 Observed Store checker_apply_expr_lookup checker_expr_fresh_lookup checker_esp_find_lookup checker_expr_node_lookup
 checker_intern_bvar_complete_lookup checker_bvar_find_keyed_lookup checker_bvar_push_complete_lookup
 checker_front_expr_id_closed ltac:(vm_compute;reflexivity)Run).
Qed.
Print Assumptions checker_apply_bvar_seven_stores.
Theorem checker_apply_source_bvar_seven graph fuel s i n tag index a b c returned final:
 LineOutputWords(heap s)(LRExpr i(ERBvar n))tag index a b c->
 ExprObserved graph(heap s)->
 TripleExprStores graph(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ wordId index=i /\ exists graph' value,
 ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\ ExprViewsExtend graph graph' /\
 (forall N L names levels lists rest,denoteMemoryExpr N L names levels lists(heap final)(Datatypes.S rest)value=Some(TreeBvar n)) /\
 exists putFuel built writeValues,ConstructorFrame CBVar(heap s)(heap built) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros[SourceIndex[Tag SourceArgument]]Observed Store Run;subst tag.
 destruct(checker_apply_bvar_seven_stores graph fuel s index a b c returned final Observed Store Run)
 as[Returned[Locals[Index[Argument[graph'[value[AfterObserved[AfterStore[Ext[View Written]]]]]]]]]].
 split;[exact Returned|];split;[exact Locals|];split;[exact(SourceIndex Index)|].
 exists graph',value;split;[exact AfterObserved|];split;[exact AfterStore|];split;[exact Ext|];split;[|exact Written].
 intros N L names levels lists rest;cbn[denoteMemoryExpr];rewrite View.
 change(Some(@TreeBvar N L(wordId a))=Some(TreeBvar n));unfold wordId;now rewrite(SourceArgument Argument).
Qed.
Print Assumptions checker_apply_source_bvar_seven.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontBvarSeven.v').write_text(TEXT)
 print('Generated actual bvar application, exact source readback and real handle write.')
if __name__=='__main__':main()
