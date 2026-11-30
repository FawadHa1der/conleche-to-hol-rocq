#!/usr/bin/env python3
"""Connect the pinned original expression-view body to its exact tag and payload theorem."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPackKey AguaLArenaLevelColumnCode
 AguaLArenaHandleTagTable AguaLExprViewCode AguaLExprViewExecution AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPackKey AguaLArenaLevelColumnCode
 AguaLArenaHandleTagTable AguaLExprViewCode AguaLExprViewExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_expr_view_definition:AguaCheckerSourceFn@VIEW@=exactExprView arenaTagTable.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_expr_view_lookup:lookup AguaCheckerSourceProgram "e_view"=Some(exactExprView arenaTagTable).
Proof. rewrite <-checker_expr_view_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_expr_view fuel s h returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"e_view"[h]s=Ok(returned,final)->
 final=s/\exists a b c,returned=[handleTagWord arenaTagTable h;a;b;c]/\
 (handleTagWord arenaTagTable h=W 6->a=keyLow(readWord(heap s)(tierA 29(handleTierWord h))(handleIndexWord h))/\
                                  b=keyHigh(readWord(heap s)(tierA 29(handleTierWord h))(handleIndexWord h)))/\
 (handleTagWord arenaTagTable h=W 2->a=readWord(heap s)(tierA 16(handleTierWord h))(handleIndexWord h)).
Proof. apply expr_view;exact checker_expr_view_lookup. Qed.
Print Assumptions checker_expr_view.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='e_view')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@VIEW@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerExprView.v').write_text(text)
 print('Generated exact original e_view return and payload refinement.')
if __name__=='__main__':main()
