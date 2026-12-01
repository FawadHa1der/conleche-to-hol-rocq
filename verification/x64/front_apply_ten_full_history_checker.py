#!/usr/bin/env python3
"""Preserve the complete earlier declaration arena through all ten actual expression cases."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLArenaUniverseListRelation
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontNatSpanLineResultPayload
 AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed
 AguaCheckerSourceProgram AguaCheckerFrontTenSourceState AguaCheckerFrontTenViews AguaCheckerFrontDeclarationArrayFrame.
Import ListNotations X64Words AguaL AguaLArenaUniverseListRelation AguaLFrontEightSourceState
 AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontNatSpanLineResultPayload
 AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_ten_full_history names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 NatSpanOutputWords(heap s)(ScanTypes.LRExpr i(tenScanRecord record))tag index a b c->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\exists lists' graph' persistent' scratch' value st',
 applyLine st(tenFrontendLine i record)=inr st'/\
 TenSourceState names levels lists' graph' persistent' scratch'(heap final)((i,value)::handles)nameHandles levelHandles st'/\
 st_names st'=st_names st/\st_levels st'=st_levels st/\st_decls st'=st_decls st/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(st_decls st').
Proof.
 intros Payload Before Ready Arena Size Run.
 destruct(checker_apply_ten_source names levels lists graph persistent scratch fuel s i record tag index a b c returned final
 handles nameHandles levelHandles st Payload Before Size Run)
 as(Returned & Locals & lists' & graph' & persistent' & scratch' & value & st' & Applied & After & Names & Levels & Decls).
 pose proof(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After)as Earlier.
 destruct(checker_apply_ten_views names levels lists graph persistent scratch fuel s i record tag index a b c returned final
 handles nameHandles levelHandles st lists' graph' Payload Before Size Run
 (universe_list_store_observed lists' _ (proj1(eight_lists _ _ _ _ _ _ _ _ _ Earlier)))
 (eight_observed _ _ _ _ _ _ _ _ _ Earlier))as[ListViews ExprViews].
 destruct(checker_declaration_arrays_frame "apply_expr"(Datatypes.S fuel)[tag;index;a;b;c]s returned final checker_declaration_apply_expr_frame_member Run)as[Rows Params].
 split;[exact Returned|split;[exact Locals|exists lists',graph',persistent',scratch',value,st']].
 split;[exact Applied|split;[exact After|split;[exact Names|split;[exact Levels|split;[exact Decls|split]]]]].
 - exact(param_ready_array(heap s)(heap final)Params Ready).
 - rewrite Decls;exact(full_declaration_mixed_arena names names levels levels lists lists' graph graph' persistent persistent' scratch scratch'
   (heap s)(heap final)handles((i,value)::handles)nameHandles nameHandles levelHandles levelHandles st st'(st_decls st)
   Before After(fun _ _ H=>H)(fun _ _ _ H=>H)ListViews ExprViews Rows Params Ready Arena).
Qed.
Print Assumptions checker_apply_ten_full_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontApplyTenFullHistory.v').write_text(TEXT)
 print('Generated all-ten actual expression application preserving complete earlier declarations.')
if __name__=='__main__':main()
