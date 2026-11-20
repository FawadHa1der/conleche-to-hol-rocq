#!/usr/bin/env python3
"""Bind the complete expression sparse put, including growth, to exact source."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoPutCode AguaLArenaMemoGrowCode
 AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontSourcePutGeneral AguaCheckerFrontExpression AguaCheckerSourceProgram @PART@.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoPutCode AguaLArenaMemoGrowCode
 AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontSourcePutGeneral.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_esp_put_complete_definition:AguaCheckerSourceFn@INDEX@=
 exactMemoPut(MemoSchema 74(W 68))(memoGrowBlock(MemoSchema 74(W 68))).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_esp_put_complete_lookup:lookup AguaCheckerSourceProgram "esp_put"=
 Some(exactMemoPut(MemoSchema 74(W 68))(memoGrowBlock(MemoSchema 74(W 68)))).
Proof. rewrite <-checker_esp_put_complete_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_expr_source_put fuel s index value returned final handles:
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))(heap s)handles->U value<4294967296->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_put"[index;value]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))(heap final)((wordId index,value)::handles).
Proof.
 intros Table Fits Run;exact(front_source_put_general AguaCheckerSourceProgram fuel "expr_put" 66(W 72)
 (MemoSchema 74(W 68))"esp_find" "esp_put"s index value returned final handles
 checker_expr_put_lookup checker_esp_find_lookup checker_esp_put_complete_lookup
 ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Table Fits Run).
Qed.
Print Assumptions checker_expr_source_put.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='esp_put')
 text=HEADER.replace('@PART@',f'AguaCheckerSourcePart{i//32:03d}').replace('@INDEX@',f'{i:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontExprPut.v').write_text(text)
 print('Generated actual expression sparse growth and source table cons update.')
if __name__=='__main__':main()
