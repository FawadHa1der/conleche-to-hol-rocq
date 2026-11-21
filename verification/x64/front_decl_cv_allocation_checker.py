#!/usr/bin/env python3
"""Derive parameter allocation and old-row lifetime from the actual declaration CV loader."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontParamSlice AguaLFrontParamAllocation AguaLFrontParamArrayFrame
 AguaLFrontTenSourceState AguaLFrontDeclRowLifetime AguaCheckerSourceProgram AguaCheckerFrontDeclCv AguaCheckerFrontParamPut.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontParamSlice AguaLFrontParamAllocation AguaLFrontParamArrayFrame AguaLFrontTenSourceState AguaLFrontDeclRowLifetime.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_decl_cv_allocation fuel s n ps ty returned final:
 ParamReady(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"decl_cv"[n;ps;ty]s=Ok(returned,final)->
 exists nh th base count,returned=[nh;th;base;count]/\readWord(heap s)(tier0 68)(W 0)=base/\
 U(readWord(heap final)(tier0 68)(W 0))=U base+U count/\ParamSlice(heap final)base count/\
 U(readWord(heap s)(tier0 68)(W 0))<=U(readWord(heap final)(tier0 68)(W 0))/\
 ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0))/\ParamArrayFrame(heap s)(heap final).
Proof.
 intros Ready Run;destruct(checker_decl_cv_calls fuel s n ps ty returned final Run)
 as(_ & _ & nh & th & pv & Name & Ty & Params & Returned).
 destruct(checker_lp_put_execution fuel s ps pv final Params)as[Locals Model].
 destruct(param_put_allocation fuel(heap s)ps pv(heap final)Ready Model)
 as(base & count & Values & Base & Header & Slice & Monotone).
 exists nh,th,base,count;split;[rewrite Returned,Values;reflexivity|split;[exact Base|split;[exact Header|split;[exact Slice|split;[exact Monotone|split]]]]].
 - eapply param_put_model_prefix;[exact Ready|exact Model].
 - eapply param_put_model_array_frame;exact Model.
Qed.
Theorem checker_decl_cv_old_row names levels lists graph persistent scratch fuel s n ps ty returned final
 handles nameHandles levelHandles raw index declaration:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 LiveDeclarationRow levels(heap s)index declaration->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"decl_cv"[n;ps;ty]s=Ok(returned,final)->
 LiveDeclarationRow levels(heap final)index declaration.
Proof.
 intros Ready State Row Run;pose proof(checker_decl_cv_allocation fuel s n ps ty returned final Ready Run)as Allocation.
 destruct Allocation as(nh & th & base & count & Returned & Base & Header & Slice & Monotone & Prefix & Array).
 destruct(checker_decl_cv_calls fuel s n ps ty returned final Run)as(_ & _ & nh' & th' & pv & Name & Ty & Params & Values).
 pose proof(checker_lp_put_source_state fuel s ps pv final names levels lists graph persistent scratch handles nameHandles levelHandles raw State Params)as After.
 eapply declaration_rows_parameter_growth;[exact State|exact After|exact Ready|exact Prefix|exact Monotone|apply Array;discriminate|exact Row].
Qed.
Print Assumptions checker_decl_cv_allocation.
Print Assumptions checker_decl_cv_old_row.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclCvAllocation.v').write_text(TEXT)
 print('Generated original declaration CV allocation bounds and old-row parameter lifetime.')
if __name__=='__main__':main()
