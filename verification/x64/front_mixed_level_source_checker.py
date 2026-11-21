#!/usr/bin/env python3
"""Integrate all original level source records with the full mixed expression invariant."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_apply_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState
 AguaCheckerFrontLevelApplyNonExpr AguaCheckerFrontNamePoolBounds.
Import AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState.
Theorem checker_apply_mixed_source_level names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 LineOutputWords(heap s)(ScanTypes.LRLevel i record)tag index a b c->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists levels' value st',
 applyLine st(sourceLevelLine i record)=inr st' /\
 TenSourceState names levels' lists graph persistent scratch(heap final)handles nameHandles((i,value)::levelHandles)st' /\
 st_exprs st'=st_exprs st /\st_decls st'=st_decls st.
Proof.
 intros Payload Initial Run;pose proof Initial as[[State Pool Bounded _ _ _ _ _ _ _ Levels Names] _].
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
 State Names Levels Child)as(ChildResult & Locals & levels' & value & line & st' & Line & Applied & Views & After & NamesAfter & LevelsAfter & Exprs & Decls).
 rewrite(source_level_line i record tag index a b Index Arguments)in Line;injection Line as Same;subst line.
 pose proof(nonexpr_plain_call _ _ Pool(checker_apply_level_nonexpr_frame fuel[index;sub tag(W 2);a;b]s child final Child))as Frame.
 pose proof(checker_apply_level_name_pool_bound fuel[index;sub tag(W 2);a;b]s child final Child Bounded)as FinalBounded.
 pose proof(mixed_source_state names names levels levels' lists graph persistent scratch _ _ handles nameHandles nameHandles levelHandles((wordId index,value)::levelHandles)st st'
 Initial Frame(fun _ _ H=>H)Views After FinalBounded NamesAfter LevelsAfter Exprs)as Complete.
 rewrite Index in Complete;split;[exact Returned|split;[exact Locals|exists levels',value,st';exact(conj Applied(conj Complete(conj Exprs Decls)))]].
Qed.
Print Assumptions checker_apply_mixed_source_level.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontMixedLevelSource.v').write_text(HEADER+TEXT)
 print('Generated all actual level records preserving complete mixed expression resources.')
if __name__=='__main__':main()
