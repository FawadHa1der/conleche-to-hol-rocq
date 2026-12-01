#!/usr/bin/env python3
"""Preserve every complete previously allocated ordinary or inductive declaration through the complete original apply_decl call."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontParamPutReady AguaLFrontParamArrayFrame AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena
 AguaCheckerSourceProgram AguaCheckerFrontApplyDecl AguaCheckerFrontDeclCv AguaCheckerFrontDeclCvAllocation
 AguaCheckerFrontParamPut AguaCheckerFrontDeclPushFullHistory AguaCheckerFrontDeclCvFullRow.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontParamPutReady AguaLFrontParamArrayFrame AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_decl_full_history names levels lists graph persistent scratch fuel s tag n ps ty value hint height flags returned final
 handles nameHandles levelHandles raw:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"apply_decl"
 [tag;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 FullDeclarationRowsPreserved levels(heap s)(heap final)/\U(fullDeclarationCount(heap final))=U(fullDeclarationCount(heap s))+1.
Proof.
 intros Ready State Run.
 destruct(checker_apply_decl_calls(Datatypes.S fuel)s tag n ps ty value hint height flags returned final Run)
 as(cvv & sc & kv & vh & pushed & Cv & Accepted & Body & Push & Returned).
 destruct(checker_decl_cv_calls fuel s n ps ty cvv sc Cv)as(_ & _ & nh & th & pv & Name & Ty & Params & Values).
 pose proof(checker_lp_put_source_state fuel s ps pv sc names levels lists graph persistent scratch handles nameHandles levelHandles raw State Params)as State'.
 destruct(checker_decl_cv_allocation fuel s n ps ty cvv sc Ready Cv)
 as(nh' & th' & base & count & Values' & OldTop & NewTop & Slice & Monotone & Prefix & Array).
 destruct(checker_lp_put_execution fuel s ps pv sc Params)as[_ Model].
 pose proof(proj1(param_put_model_ready fuel(heap s)ps pv(heap sc)Ready Model))as ReadyFinal.
 assert(Header:fullDeclarationCount(heap sc)=fullDeclarationCount(heap s)).
 { unfold fullDeclarationCount,readWord;rewrite Array by discriminate;reflexivity. }
 destruct(checker_decl_push_full_history names levels lists graph persistent scratch(Datatypes.S fuel)sc
 [hd(W 0)kv;hd(W 0)cvv;hd(W 0)(tl(tl cvv));hd(W 0)(tl(tl(tl cvv)));hd(W 0)(tl cvv);vh;hd(W 0)(tl kv);height]
 pushed final handles nameHandles levelHandles raw eq_refl ReadyFinal State' Push)as[Rows Count].
 split.
 - intros index declaration Older Meaning;apply Rows;[rewrite Header;exact Older|].
   exact(checker_decl_cv_full_row names levels lists graph persistent scratch fuel s n ps ty cvv sc handles nameHandles levelHandles raw
   index declaration Ready State Meaning Cv).
 - rewrite Header in Count;exact Count.
Qed.
Print Assumptions checker_apply_decl_full_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontApplyDeclFullHistory.v').write_text(TEXT)
 print('Generated complete actual ordinary application preservation of prior declaration history.')
if __name__=='__main__':main()
