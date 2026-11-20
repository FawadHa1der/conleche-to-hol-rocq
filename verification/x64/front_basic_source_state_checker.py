#!/usr/bin/env python3
"""Preserve a single concrete source invariant through all five basic expressions."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontBasicSourceState
 AguaLFrontBasicLineFrame AguaLFrontPackedSource AguaCheckerSourceProgram AguaCheckerFrontBvarBasicMemory
 AguaCheckerFrontSortBasic AguaCheckerFrontPackedBasicSource.
Import ListNotations X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontBasicSourceState
 AguaLFrontBasicLineFrame AguaLFrontPackedSource ScanTypes.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_apply_basic_source names levels lists graph fuel s i record tag index a b c returned final handles levelHandles st:
 LineOutputWords(heap s)(LRExpr i(basicScanRecord record))tag index a b c->
 BasicSourceState names levels lists graph(heap s)handles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists graph' value st',
 applyLine st(basicFrontendLine i record)=inr st' /\
 BasicSourceState names levels lists graph'(heap final)((i,value)::handles)levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\BasicLineFrame(heap s)(heap final).
Proof.
 intros Payload[Shared Observed Stores Exprs Levels]Run;destruct record as[n|u|k x y].
 - destruct(checker_apply_source_bvar_memory_basic names levels lists graph fuel s i n tag index a b c returned final handles st
 Payload Observed Shared Stores Exprs Run)as[Returned[Locals[graph'[value[st'[Applied[AfterShared[AfterObserved[AfterStores[AfterExprs[Names[LevelEq[Decls Frame]]]]]]]]]]]]].
   split;[exact Returned|];split;[exact Locals|];exists graph',value,st';split;[exact Applied|];split.
   + constructor;try assumption;rewrite LevelEq;eapply basic_line_level_table;[exact Frame|exact Shared|exact Levels].
   + split;[exact Names|];split;[exact LevelEq|];split;[exact Decls|exact Frame].
 - destruct(checker_apply_source_sort_basic names levels lists graph fuel s i u tag index a b c returned final handles levelHandles st
 Payload Observed Shared Stores Levels Exprs Run)as[Returned[Locals[graph'[value[st'[Applied[AfterShared[AfterObserved[AfterStores[AfterExprs[Names[LevelEq[Decls Frame]]]]]]]]]]]]].
   split;[exact Returned|];split;[exact Locals|];exists graph',value,st';split;[exact Applied|];split.
   + constructor;try assumption;rewrite LevelEq;eapply basic_line_level_table;[exact Frame|exact Shared|exact Levels].
   + split;[exact Names|];split;[exact LevelEq|];split;[exact Decls|exact Frame].
 - destruct(checker_apply_source_packed_basic k names levels lists graph fuel s i x y tag index a b c returned final handles st
 Payload Observed Shared Stores Exprs Run)as[Returned[Locals[graph'[value[st'[Applied[AfterShared[AfterObserved[AfterStores[AfterExprs[Names[LevelEq[Decls Frame]]]]]]]]]]]]].
   split;[exact Returned|];split;[exact Locals|];exists graph',value,st';split;[exact Applied|];split.
   + constructor;try assumption;rewrite LevelEq;eapply basic_line_level_table;[exact Frame|exact Shared|exact Levels].
   + split;[exact Names|];split;[exact LevelEq|];split;[exact Decls|exact Frame].
Qed.
Print Assumptions checker_apply_basic_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontBasicSourceState.v').write_text(TEXT)
 print('Generated actual basic source-state preservation.')
if __name__=='__main__':main()
