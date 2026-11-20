#!/usr/bin/env python3
"""Connect actual bvar source application to finite memory name/level readers."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLFrontExprTable AguaLFrontMemoryExprTable
 AguaLFrontTripleExprStores AguaLFrontBasicLineFrame AguaLFrontDecodedIds AguaLFrontSourceLineResultPayload
 AguaCheckerSourceProgram AguaCheckerFrontBvarSevenTable.
Import ListNotations X64Words AguaL AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLFrontExprTable AguaLFrontMemoryExprTable
 AguaLFrontTripleExprStores AguaLFrontBasicLineFrame AguaLFrontDecodedIds AguaLFrontSourceLineResultPayload ScanTypes.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_apply_source_bvar_memory_seven names levels lists graph fuel s i n tag index a b c returned final handles st:
 LineOutputWords(heap s)(LRExpr i(ERBvar n))tag index a b c->
 ExprObserved graph(heap s)->NameLevelState names levels(heap s)->TripleExprStores graph(heap s)->
 FrontMemoryExprTable levels lists graph(heap s)handles(st_exprs st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists graph' value st',
 applyLine st(LRExprBVar i n)=inr st' /\NameLevelState names levels(heap final) /\ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\FrontMemoryExprTable levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\BasicLineFrame(heap s)(heap final).
Proof.
 intros Payload Observed Shared Stores[nf[lf Table]]Run.
 destruct(checker_apply_source_bvar_seven_table(denoteMemorySyntaxName(heap s)nf)
 (denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nf)levels lf)lists graph fuel s i n tag index a b c returned final handles st
 Payload Observed Stores Table Run)as[Returned[Locals[graph'[value[st'[Applied[AfterObserved[AfterStores[AfterTable[Names[Levels[Decls Frame]]]]]]]]]]]].
 pose proof(basic_line_shared names levels _ _ Frame Shared)as FinalShared.
 split;[exact Returned|];split;[exact Locals|];exists graph',value,st'.
 split;[exact Applied|];split;[exact FinalShared|];split;[exact AfterObserved|];split;[exact AfterStores|];split.
 - exists nf,lf;destruct AfterTable as[Physical Decoded];split;[exact Physical|].
   eapply memory_expr_decoded_extend;[exact(state_names _ _ _ Shared)|exact(state_names _ _ _ FinalShared)|
   intros h node Read;exact Read|apply Nat.le_refl|apply Nat.le_refl|exact Decoded].
 - split;[exact Names|];split;[exact Levels|];split;[exact Decls|exact Frame].
Qed.
Print Assumptions checker_apply_source_bvar_memory_seven.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontBvarSevenMemory.v').write_text(TEXT)
 print('Generated actual bvar source application with finite physical name/level readers.')
if __name__=='__main__':main()
