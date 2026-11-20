#!/usr/bin/env python3
"""Close actual bvar application through the growable source table and applyLine."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLFrontTripleExprStores AguaLFrontBasicLineFrame AguaCheckerFrontExprIdEffects.
Import AguaLFrontTripleExprStores AguaLFrontBasicLineFrame.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaMemoLayout AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaExprDenotation AguaLArenaExprDenotationProof AguaLArenaExprSyntax AguaLArenaExprMemoryReadback
 AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback AguaLFrontExprTable
 AguaLFrontSourceLineResultPayload AguaLFrontNatIds AguaLFrontDecodedIds AguaLFrontSourceIds
 AguaCheckerSourceProgram AguaCheckerFrontExpression AguaCheckerFrontBvarSeven AguaCheckerFrontExprPut ScanTypes.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaMemoLayout AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaExprDenotation AguaLArenaExprDenotationProof AguaLArenaExprSyntax AguaLArenaExprMemoryReadback
 AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback AguaLFrontExprTable
 AguaLFrontSourceLineResultPayload AguaLFrontNatIds AguaLFrontDecodedIds AguaLFrontSourceIds ScanTypes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_source_bvar_seven_table names levels lists graph fuel s i n tag index a b c returned final handles st:
 LineOutputWords(heap s)(LRExpr i(ERBvar n))tag index a b c->ExprObserved graph(heap s)->
 TripleExprStores graph(heap s)->
 FrontExprTable names levels lists graph(heap s)handles(st_exprs st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ exists graph' value st',
 applyLine st(LRExprBVar i n)=inr st' /\ ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\
 FrontExprTable names levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 st_names st'=st_names st /\ st_levels st'=st_levels st /\ st_decls st'=st_decls st /\BasicLineFrame(heap s)(heap final).
Proof.
 intros Payload Observed Store Table Run.
 destruct(checker_apply_expr_accepted fuel s tag index a b c returned final Run)as[Returned[Index[Fresh Rest]]].
 destruct(front_expr_table_fresh names levels lists graph AguaCheckerSourceProgram fuel "expr_fresh" "esp_find"
 s index[W 0]s handles(st_exprs st)checker_expr_fresh_lookup checker_esp_find_lookup Table Fresh)as[Zero[Same Missing]].
 destruct(checker_apply_source_bvar_seven graph(Datatypes.S fuel)s i n tag index a b c returned final Payload Observed Store Run)
 as[Result[Locals[SourceIndex[graph'[value[AfterObserved[AfterStore[Ext[Meaning[putFuel[built[writeValues[Frame Written]]]]]]]]]]]]].
 assert(NewMeaning:FrontExprMeaning names levels lists graph' value(EBVar n)).
 { pose proof(Meaning Syntax.Name Syntax.Level names levels lists 0%nat)as Read.
   rewrite(expr_memory_readback _ _ _ _ _ _ _ AfterObserved)in Read.
   exact(denote_expr_sound _ _ _ _ _ _ 1 value(TreeBvar n)Read). }
 destruct Table as[SourceTable Decoded].
 pose proof(constructor_expr_source_table CBVar _ _ handles Frame SourceTable)as BeforePut.
 destruct(checker_expr_source_put putFuel built index value writeValues final handles BeforePut
 (expr_meaning_fit _ _ _ _ _ _ NewMeaning)Written)as[PutReturned[PutLocals Updated]].
 rewrite SourceIndex in Missing,Updated.
 split;[exact Result|];split;[exact Locals|].
 exists graph',value,(mkStateD(st_names st)(st_levels st)((i,EBVar n)::st_exprs st)(st_decls st)).
 split;[cbn[applyLine];rewrite Missing;reflexivity|].
 split;[exact AfterObserved|];split;[exact AfterStore|];split.
 - split;[exact Updated|];apply decoded_ids_cons;[exact NewMeaning|].
   eapply decoded_ids_preserve;[exact(front_expr_meaning_extend _ _ _ _ _ Ext)|exact Decoded].
 - split;[reflexivity|];split;[reflexivity|];split;[reflexivity|].
   destruct(checker_front_expr_id_frame "expr_put" putFuel[index;value]built writeValues final ltac:(vm_compute;tauto)Written)as[_ IdFrame].
   exists(heap built);split;[left;exact Frame|exact IdFrame].
Qed.
Print Assumptions checker_apply_source_bvar_seven_table.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontBvarSevenTable.v').write_text(TEXT)
 print('Generated actual bvar source table and Frontend.applyLine composition.')
if __name__=='__main__':main()
