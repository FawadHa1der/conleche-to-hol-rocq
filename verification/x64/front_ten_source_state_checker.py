#!/usr/bin/env python3
"""Prove original apply_expr for all ten source expression constructors in one maintained state."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Complete ten-constructor original-source execution: exact frontend
    updates, concrete name/level/list/expression readers, arbitrary-precision
    numeric spans, escaped strings, shared literal stores and all source IDs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLFrontTenSourceState AguaLFrontTenSourceRecord
 AguaLFrontNatSpanLineResultPayload AguaCheckerSourceProgram AguaCheckerFrontTenEarlierSource AguaCheckerFrontLiteralFullApply.
Import ListNotations X64Words AguaL AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontNatSpanLineResultPayload.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_apply_ten_source names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 NatSpanOutputWords(heap s)(ScanTypes.LRExpr i(tenScanRecord record))tag index a b c->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists lists' graph' persistent' scratch' value st',
 applyLine st(tenFrontendLine i record)=inr st' /\
 TenSourceState names levels lists' graph' persistent' scratch'(heap final)((i,value)::handles)nameHandles levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st.
Proof.
 intros Payload State Size Run;destruct record as[record|literal].
 - destruct(checker_apply_ten_earlier_source names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st
 (natspan_eight_payload _ _ _ _ _ _ _ _ Payload)State ltac:(lia)Run)
 as(Returned & Locals & lists' & graph' & value & st' & Applied & After & Names & Levels & Decls).
 split;[exact Returned|split;[exact Locals|exists lists',graph',persistent,scratch,value,st';exact(conj Applied(conj After(conj Names(conj Levels Decls))))]].
 - destruct(natspan_literal_payload _ _ _ _ _ _ _ _ Payload)as[Index[Tag Span]];subst tag.
 destruct(checker_apply_literal_full_source literal names levels lists graph persistent scratch(Datatypes.S fuel)s i index a b c returned final handles nameHandles levelHandles st State Size Index Span Run)
 as(Returned & Locals & graph' & persistent' & scratch' & value & st' & Applied & After & Names & Levels & Decls).
 split;[exact Returned|split;[exact Locals|exists lists,graph',persistent',scratch',value,st';exact(conj Applied(conj After(conj Names(conj Levels Decls))))]].
Qed.
Print Assumptions checker_apply_ten_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontTenSourceState.v').write_text(TEXT)
 print('Generated complete original all-ten expression source-state semantics.')
if __name__=='__main__':main()
