#!/usr/bin/env python3
"""Retain the complete ten-constructor state through every earlier expression line."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Earlier expression source execution is now closed under the full
    literal invariant, without assuming the hidden output graph layout. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontEightSourceState AguaLFrontTenSourceState
 AguaLArenaExprLiteralUpdate AguaLArenaLiteralRawProjection AguaCheckerSourceProgram AguaCheckerFrontEightSourceState AguaCheckerFrontEarlierLiteralStore.
Import ListNotations ScanTypes X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontEightSourceState AguaLFrontTenSourceState
 AguaLArenaExprLiteralUpdate AguaLArenaLiteralRawProjection.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_apply_ten_earlier_source names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 LineOutputWords(heap s)(LRExpr i(eightScanRecord record))tag index a b c->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists lists' graph' value st',
 applyLine st(eightFrontendLine i record)=inr st' /\
 TenSourceState names levels lists' graph' persistent scratch(heap final)((i,value)::handles)nameHandles levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st.
Proof.
 intros Payload[State Literals]Size Run.
 pose proof(checker_apply_eight_literal_graph names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st Payload State Literals Run)as Literals'.
 destruct(checker_apply_eight_source names levels lists graph fuel s i record tag index a b c returned final handles nameHandles levelHandles st Payload State Size Run)
 as(Returned & Locals & lists' & graph' & value & st' & Applied & After & Names & Levels & Decls).
 split;[exact Returned|split;[exact Locals|]].
 exists lists',(exprLiteralUpdate graph'(literalProjectedRows persistent)(literalProjectedRows scratch)),value,st'.
 split;[exact Applied|split;[exact(restore_ten_source_state names levels lists' graph graph' persistent scratch(heap final)((i,value)::handles)nameHandles levelHandles st' After Literals')|]].
 exact(conj Names(conj Levels Decls)).
Qed.
Print Assumptions checker_apply_ten_earlier_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontTenEarlierSource.v').write_text(TEXT)
 print('Generated full literal-state preservation for all earlier expression source records.')
if __name__=='__main__':main()
