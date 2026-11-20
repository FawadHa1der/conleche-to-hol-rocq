#!/usr/bin/env python3
"""Preserve a single concrete source invariant through all five basic expressions."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontSevenSourceState
 AguaLFrontSevenLineFrame AguaLFrontPackedSource AguaCheckerSourceProgram AguaCheckerFrontBvarSevenMemory
 AguaCheckerFrontSortSeven AguaCheckerFrontPackedSevenSource AguaCheckerFrontWholeLetProjActual.
Import ListNotations X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontSevenSourceState
 AguaLFrontSevenLineFrame AguaLFrontPackedSource ScanTypes.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_apply_seven_source names levels lists graph fuel s i record tag index a b c returned final handles levelHandles st:
 LineOutputWords(heap s)(LRExpr i(sevenScanRecord record))tag index a b c->
 SevenSourceState names levels lists graph(heap s)handles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists graph' value st',
 applyLine st(sevenFrontendLine i record)=inr st' /\
 SevenSourceState names levels lists graph'(heap final)((i,value)::handles)levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\SevenLineFrame(heap s)(heap final).
Proof.
 intros Payload[Shared Observed Stores Exprs Levels[nameHandles NamesTable]]Run;destruct record as[n|u|k x y|k x y z].
 - destruct(checker_apply_source_bvar_memory_seven names levels lists graph fuel s i n tag index a b c returned final handles st
 Payload Observed Shared Stores Exprs Run)as[Returned[Locals[graph'[value[st'[Applied[AfterShared[AfterObserved[AfterStores[AfterExprs[Names[LevelEq[Decls Frame]]]]]]]]]]]]].
   split;[exact Returned|];split;[exact Locals|];exists graph',value,st';split;[exact Applied|];split.
   + constructor;try assumption.
     * rewrite LevelEq;eapply seven_line_level_table;[left;exact Frame|exact Shared|exact Levels].
     * exists nameHandles;rewrite Names;eapply seven_line_name_table;[left;exact Frame|exact Shared|exact NamesTable].
   + split;[exact Names|];split;[exact LevelEq|];split;[exact Decls|left;exact Frame].
 - destruct(checker_apply_source_sort_seven names levels lists graph fuel s i u tag index a b c returned final handles levelHandles st
 Payload Observed Shared Stores Levels Exprs Run)as[Returned[Locals[graph'[value[st'[Applied[AfterShared[AfterObserved[AfterStores[AfterExprs[Names[LevelEq[Decls Frame]]]]]]]]]]]]].
   split;[exact Returned|];split;[exact Locals|];exists graph',value,st';split;[exact Applied|];split.
   + constructor;try assumption.
     * rewrite LevelEq;eapply seven_line_level_table;[left;exact Frame|exact Shared|exact Levels].
     * exists nameHandles;rewrite Names;eapply seven_line_name_table;[left;exact Frame|exact Shared|exact NamesTable].
   + split;[exact Names|];split;[exact LevelEq|];split;[exact Decls|left;exact Frame].
 - destruct(checker_apply_source_packed_seven k names levels lists graph fuel s i x y tag index a b c returned final handles st
 Payload Observed Shared Stores Exprs Run)as[Returned[Locals[graph'[value[st'[Applied[AfterShared[AfterObserved[AfterStores[AfterExprs[Names[LevelEq[Decls Frame]]]]]]]]]]]]].
   split;[exact Returned|];split;[exact Locals|];exists graph',value,st';split;[exact Applied|];split.
   + constructor;try assumption.
     * rewrite LevelEq;eapply seven_line_level_table;[left;exact Frame|exact Shared|exact Levels].
     * exists nameHandles;rewrite Names;eapply seven_line_name_table;[left;exact Frame|exact Shared|exact NamesTable].
   + split;[exact Names|];split;[exact LevelEq|];split;[exact Decls|left;exact Frame].
 - destruct(checker_apply_triple_source_actual k names levels lists graph fuel s i x y z tag index a b c returned final handles nameHandles levelHandles st
 Payload Observed Shared Stores NamesTable Levels Exprs Run)as[Returned[Locals[graph'[value[st'[Applied[AfterShared[AfterObserved[AfterStores[AfterExprs[AfterNames[AfterLevels[Names[LevelEq[Decls Frame]]]]]]]]]]]]]]].
   split;[exact Returned|];split;[exact Locals|];exists graph',value,st';split;[exact Applied|];split.
   + constructor;try assumption;exists nameHandles;exact AfterNames.
   + split;[exact Names|];split;[exact LevelEq|];split;[exact Decls|right;exists k;exact Frame].
Qed.
Print Assumptions checker_apply_seven_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontSevenSourceState.v').write_text(TEXT)
 print('Generated actual basic source-state preservation.')
if __name__=='__main__':main()
