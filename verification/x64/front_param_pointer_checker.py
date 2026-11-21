#!/usr/bin/env python3
"""Bind exact parsed declaration parameters to the original loader's physical output."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontSourceConstantPayload
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontParamPutModel AguaLFrontParamPutRoom AguaLFrontParamPutValues
 AguaLFrontParamPutReady AguaLFrontParamPutPrefix AguaLFrontParamPointerMeaning AguaCheckerSourceProgram AguaCheckerFrontParamPut.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontSourceConstantPayload
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontParamPutModel AguaLFrontParamPutRoom AguaLFrontParamPutValues
 AguaLFrontParamPutReady AguaLFrontParamPutPrefix AguaLFrontParamPointerMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W paramPutModel.
Theorem checker_lp_put_pointer names levels lists graph persistent scratch fuel s start ids values final handles nameHandles levelHandles st:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->ListPointer(heap s)start ids->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lp_put"[start]s=Ok(values,final)->
 locals final=locals s /\ParamReady(heap final) /\ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0)) /\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st /\
 exists base count params,values=[base;count] /\U count=Z.of_nat(List.length ids) /\
 table_get_list(st_names st)ids=Some params /\Forall2(FrontNameMeaning(heap final))(paramWords(heap final)base count)params.
Proof.
 intros Ready State Size Pointer Run.
 destruct(checker_lp_put_execution fuel s start values final Run)as[Locals Model].
 destruct(param_put_pointer_meaning names levels fuel(heap s)start ids values(heap final)nameHandles(st_names st)
 Ready(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ State))
 (eight_name_ids _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ State))Size Pointer Model)as[Shared[Table Meaning]].
 split;[exact Locals|split;[exact(proj1(param_put_model_ready fuel(heap s)start values(heap final)Ready Model))|split]].
 - exact(param_put_model_prefix fuel(heap s)start values(heap final)Ready Model).
 - split;[eapply checker_lp_put_source_state;[exact State|exact Run]|exact Meaning].
Qed.
Print Assumptions checker_lp_put_pointer.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontParamPointer.v').write_text(TEXT)
    print('Generated exact parsed declaration-parameter hydration and preservation.')
if __name__=='__main__':main()
