#!/usr/bin/env python3
"""Connect actual accepted name/level application to direct source payloads and arenas."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaNameLevelState AguaLFrontNatIds
 AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelLine AguaLFrontApplyRecChild
 AguaLFrontSourceLineResultPayload AguaLFrontSourceNameApplyArguments AguaLFrontSourceLevelApplyArguments
 AguaLFrontSourceNameLevelLines AguaCheckerSourceProgram AguaCheckerFrontApplyRec
 AguaCheckerFrontApplyStr AguaCheckerFrontNumberApply AguaCheckerFrontLevelApply Scan ScanTypes.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaNameLevelState AguaLFrontNatIds AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontLevelLine AguaLFrontApplyRecChild AguaLFrontSourceLineResultPayload AguaLFrontSourceNameApplyArguments
 AguaLFrontSourceLevelApplyArguments AguaLFrontSourceNameLevelLines ScanTypes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
'''
NAME=r'''(** Actual apply_rec selects and executes the real string/numeric-name
    helpers. Its retained parser payload determines the exact source line,
    whose resulting name table is represented by the physical final arena. *)
Theorem checker_apply_source_name names levels fuel s i record tag index a b c returned final nameHandles levelHandles st:
 LineOutputWords(heap s)(ScanTypes.LRName i record)tag index a b c->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->
 FrontNameTable(heap s)nameHandles(st_names st)->FrontLevelTable levels(heap s)levelHandles(st_levels st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\exists names' value st',
 applyLine st(sourceNameLine i record)=inr st'/\NameViewsExtend names names'/\NameLevelState names' levels(heap final)/\
 FrontNameTable(heap final)((i,value)::nameHandles)(st_names st')/\
 FrontLevelTable levels(heap final)levelHandles(st_levels st')/\st_exprs st'=st_exprs st/\st_decls st'=st_decls st.
Proof.
 intros Payload Size Pool Bounded State Names Levels Run.
 destruct(source_name_apply_arguments AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level"
 s(heap s)i record tag index a b c returned final Payload Size checker_apply_rec_lookup Run)as[Index Arguments].
 destruct record as[pre text|pre n];cbn[NameApplication]in Arguments;destruct Arguments as[Tag[Prefix Rest]];subst tag.
 - destruct(apply_rec_child AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level"
 s(W 1)index a b c returned final checker_apply_rec_lookup ltac:(discriminate)ltac:(discriminate)Run)as[Returned[child Child]].
 change(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_str"[index;a;b;c]s=Ok(child,final))in Child.
 destruct(checker_apply_str_source names levels fuel s index a b c child final nameHandles levelHandles st
 Pool Bounded State Names Levels Child)as[ChildResult[Locals[output[names'[value[st'[Decoded[Applied[Views[After[NameTable[LevelTable[FinalPool[FinalBounded[Exprs Decls]]]]]]]]]]]]]]].
 destruct Rest as[Expected Valid];rewrite Expected in Decoded;injection Decoded as Same;subst output.
 split;[exact Returned|split;[exact Locals|]];exists names',value,st'.
 cbn[sourceNameLine];rewrite <-Index,<-Prefix;repeat first[assumption|split].
 - destruct(apply_rec_child AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level"
 s(W 2)index a b c returned final checker_apply_rec_lookup ltac:(discriminate)ltac:(discriminate)Run)as[Returned[child Child]].
 change(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_nnum"[index;a;b]s=Ok(child,final))in Child.
 destruct(checker_apply_nnum_source names levels fuel s index a b child final nameHandles levelHandles st
 State Names Levels Child)as[ChildResult[Locals[names'[value[st' Post]]]]].
 split;[exact Returned|split;[exact Locals|]];exists names',value,st'.
 cbn[sourceNameLine];rewrite <-Index,<-Prefix,<-Rest;exact Post.
Qed.
Print Assumptions checker_apply_source_name.
'''
LEVEL=r'''(** Actual apply_rec level dispatch hydrates the exact direct source
    level record into the physical level arena and decoded stream table. *)
Theorem checker_apply_source_level names levels fuel s i record tag index a b c returned final nameHandles levelHandles st:
 LineOutputWords(heap s)(ScanTypes.LRLevel i record)tag index a b c->
 NameLevelState names levels(heap s)->FrontNameTable(heap s)nameHandles(st_names st)->
 FrontLevelTable levels(heap s)levelHandles(st_levels st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\exists levels' value st',
 applyLine st(sourceLevelLine i record)=inr st'/\LevelViewsExtend levels levels'/\NameLevelState names levels'(heap final)/\
 FrontNameTable(heap final)nameHandles(st_names st')/\
 FrontLevelTable levels'(heap final)((i,value)::levelHandles)(st_levels st')/\st_exprs st'=st_exprs st/\st_decls st'=st_decls st.
Proof.
 intros Payload State Names Levels Run.
 destruct(source_level_apply_arguments AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level"
 s(heap s)i record tag index a b c returned final Payload checker_apply_rec_lookup Run)as[Index Arguments].
 assert(Kind:U tag=3\/U tag=4\/U tag=5\/U tag=6).
 { destruct record;cbn[LevelApplication]in Arguments;destruct Arguments as[Tag Values];subst tag;intuition congruence. }
 assert(Nonzero:U tag<>0)by(destruct Kind as[Kind|[Kind|[Kind|Kind]]];rewrite Kind;discriminate).
 assert(Nonmeta:U tag<>7)by(destruct Kind as[Kind|[Kind|[Kind|Kind]]];rewrite Kind;discriminate).
 destruct(apply_rec_child AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level"
 s tag index a b c returned final checker_apply_rec_lookup Nonzero Nonmeta Run)as[Returned[child Child]].
 assert(One:(U tag=?1)=false)by(apply Z.eqb_neq;destruct Kind as[Kind|[Kind|[Kind|Kind]]];rewrite Kind;discriminate).
 assert(Two:(U tag=?2)=false)by(apply Z.eqb_neq;destruct Kind as[Kind|[Kind|[Kind|Kind]]];rewrite Kind;discriminate).
 unfold applyRecChild in Child;rewrite One,Two in Child.
 destruct(checker_apply_level_source names levels fuel s index(sub tag(W 2))a b child final nameHandles levelHandles st
 State Names Levels Child)as[ChildResult[Locals[levels'[value[line[st'[Line Post]]]]]]].
 rewrite(source_level_line i record tag index a b Index Arguments)in Line;injection Line as Same;subst line.
 split;[exact Returned|split;[exact Locals|]];exists levels',value,st'.
 rewrite Index in Post;exact Post.
Qed.
Print Assumptions checker_apply_source_level.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned staged source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for n,t in [('Name',NAME),('Level',LEVEL)]:(a.output/('AguaCheckerFrontSource'+n+'Apply.v')).write_text(HEADER+t)
 print('Generated actual source-name and source-level arena application bridges.')
if __name__=='__main__':main()
