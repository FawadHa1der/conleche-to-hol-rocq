#!/usr/bin/env python3
"""Integrate actual string/numeric source-name records with complete expression resources."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_apply_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState
 AguaCheckerFrontNNumApplyNonExpr AguaCheckerFrontNamePoolBounds AguaCheckerFrontStringNameFrame.
Import AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState.
Theorem checker_apply_mixed_source_name names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 LineOutputWords(heap s)(ScanTypes.LRName i record)tag index a b c->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists names' value st',
 applyLine st(sourceNameLine i record)=inr st' /\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles((i,value)::nameHandles)levelHandles st' /\
 st_exprs st'=st_exprs st /\st_decls st'=st_decls st.
Proof.
 intros Payload Size Initial Run.
 pose proof Initial as[[State Pool Bounded _ _ _ _ _ _ _ Levels Names] _].
 destruct(source_name_apply_arguments AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level"
 s(heap s)i record tag index a b c returned final Payload Size checker_apply_rec_lookup Run)as[Index Arguments].
 destruct record as[pre text|pre n];cbn[NameApplication]in Arguments;destruct Arguments as[Tag[Prefix Rest]];subst tag.
 - destruct(apply_rec_child AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level"
 s(W 1)index a b c returned final checker_apply_rec_lookup ltac:(discriminate)ltac:(discriminate)Run)as[Returned[child Child]].
 change(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_str"[index;a;b;c]s=Ok(child,final))in Child.
 destruct(checker_apply_str_source names levels fuel s index a b c child final nameHandles levelHandles st
 Pool Bounded State Names Levels Child)as[ChildResult[Locals[output[names'[value[st'[Decoded[Applied[Views[After[NameTable[LevelTable[FinalPool[FinalBounded[Exprs Decls]]]]]]]]]]]]]]].
 destruct Rest as[Expected Valid];rewrite Expected in Decoded;injection Decoded as Same;subst output.
 pose proof(mixed_source_state names names' levels levels lists graph persistent scratch _ _ handles nameHandles((wordId index,value)::nameHandles)levelHandles levelHandles st st'
 Initial(checker_apply_str_call_frame fuel s index a b c child final Pool Child)Views(fun _ _ _ H=>H)After FinalBounded NameTable LevelTable Exprs)as Complete.
 rewrite Index in Complete;split;[exact Returned|split;[exact Locals|exists names',value,st';split]].
 + cbn[sourceNameLine];rewrite <-Index,<-Prefix;exact Applied.
 + exact(conj Complete(conj Exprs Decls)).
 - destruct(apply_rec_child AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level"
 s(W 2)index a b c returned final checker_apply_rec_lookup ltac:(discriminate)ltac:(discriminate)Run)as[Returned[child Child]].
 change(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_nnum"[index;a;b]s=Ok(child,final))in Child.
 destruct(checker_apply_nnum_source names levels fuel s index a b child final nameHandles levelHandles st
 State Names Levels Child)as[ChildResult[Locals[names'[value[st'[Applied[Views[After[NameTable[LevelTable[Exprs Decls]]]]]]]]]]].
 pose proof(nonexpr_plain_call _ _ Pool(checker_apply_nnum_nonexpr_frame fuel[index;a;b]s child final Child))as Frame.
 pose proof(checker_apply_nnum_name_pool_bound fuel[index;a;b]s child final Child Bounded)as FinalBounded.
 pose proof(mixed_source_state names names' levels levels lists graph persistent scratch _ _ handles nameHandles((wordId index,value)::nameHandles)levelHandles levelHandles st st'
 Initial Frame Views(fun _ _ _ H=>H)After FinalBounded NameTable LevelTable Exprs)as Complete.
 rewrite Index in Complete;split;[exact Returned|split;[exact Locals|exists names',value,st';split]].
 + cbn[sourceNameLine];rewrite <-Index,<-Prefix,<-Rest;exact Applied.
 + exact(conj Complete(conj Exprs Decls)).
Qed.
Print Assumptions checker_apply_mixed_source_name.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontMixedNameSource.v').write_text(HEADER+TEXT)
 print('Generated actual mixed name source records preserving all ten expression resources.')
if __name__=='__main__':main()
