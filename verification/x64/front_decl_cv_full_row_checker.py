#!/usr/bin/env python3
"""Retain full ordinary and inductive rows through the actual ordinary CV loader."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutReady
 AguaLFrontParamArrayFrame AguaLFrontTenSourceState AguaLFrontInductiveMixedFrame AguaLFrontFullDeclarationRow
 AguaLFrontFullDeclarationFrame AguaCheckerSourceProgram AguaCheckerFrontDeclCv AguaCheckerFrontDeclCvAllocation AguaCheckerFrontParamPut.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutReady
 AguaLFrontParamArrayFrame AguaLFrontTenSourceState AguaLFrontInductiveMixedFrame AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_decl_cv_full_row names levels lists graph persistent scratch fuel s n ps ty returned final
 handles nameHandles levelHandles raw index declaration:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 FullDeclarationRow levels(heap s)index declaration->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"decl_cv"[n;ps;ty]s=Ok(returned,final)->
 FullDeclarationRow levels(heap final)index declaration.
Proof.
 intros Ready State Row Run.
 destruct(checker_decl_cv_allocation fuel s n ps ty returned final Ready Run)
 as(nh & th & base & count & Returned & Base & Header & Slice & Monotone & Prefix & Array).
 destruct(checker_decl_cv_calls fuel s n ps ty returned final Run)as(_ & _ & nh' & th' & pv & Name & Ty & Params & Values).
 pose proof(checker_lp_put_source_state fuel s ps pv final names levels lists graph persistent scratch handles nameHandles levelHandles raw State Params)as After.
 destruct(checker_lp_put_execution fuel s ps pv final Params)as[_ Model].
 pose proof(proj1(param_put_model_ready fuel(heap s)ps pv(heap final)Ready Model))as ReadyFinal.
 eapply full_declaration_row_prefix;[|exact Ready|exact ReadyFinal|exact Prefix|exact Monotone| |exact Row].
 - exact(inductive_mixed_readback names names levels levels lists lists graph graph persistent persistent scratch scratch
   (heap s)(heap final)handles handles nameHandles nameHandles levelHandles levelHandles raw raw
   State After(fun _ _ H=>H)(fun _ _ _ H=>H)(fun _ _ H=>H)(fun _ _ H=>H)).
 - intros field Bound;unfold readWord;rewrite Array by discriminate;reflexivity.
Qed.
Print Assumptions checker_decl_cv_full_row.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclCvFullRow.v').write_text(TEXT)
 print('Generated actual CV-loader preservation of complete ordinary and inductive rows.')
if __name__=='__main__':main()
