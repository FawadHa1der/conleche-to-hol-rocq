#!/usr/bin/env python3
"""Check both actual declaration-name lookup functions against the pinned program."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);row=next(i for i,f in enumerate(functions)if f[0]=='decl_declares_go');decl=next(i for i,f in enumerate(functions)if f[0]=='decl_declares')
 parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({row//32,decl//32}))
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLDeclDeclaresRows AguaLDeclDeclares
 AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLDeclDeclaresRows AguaLDeclDeclares.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_decl_declares_rows_definition:AguaCheckerSourceFn{row:04d}=exactDeclDeclaresRows "decl_declares_go".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_declares_rows_lookup:lookup AguaCheckerSourceProgram "decl_declares_go"=Some(exactDeclDeclaresRows "decl_declares_go").
Proof. rewrite <-checker_decl_declares_rows_definition;vm_compute;reflexivity. Qed.
Theorem checker_decl_declares_definition:AguaCheckerSourceFn{decl:04d}=exactDeclDeclares "decl_declares_go".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_declares_lookup:lookup AguaCheckerSourceProgram "decl_declares"=Some(exactDeclDeclares "decl_declares_go").
Proof. rewrite <-checker_decl_declares_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_decl_declares_rows fuel s base count key index values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_declares_go"[base;count;key;index]s=Ok(values,final)->
 values=[boolWord(declDeclaresRows(Z.to_nat(U count-U index))(heap s)base key index)]/\\final=s.
Proof. apply(decl_declares_rows_execution AguaCheckerSourceProgram fuel "decl_declares_go" base count key index s values final checker_decl_declares_rows_lookup). Qed.
Theorem checker_decl_declares fuel s index key values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_declares"[index;key]s=Ok(values,final)->
 values=[boolWord(declDeclares(heap s)index key)]/\\final=s.
Proof. apply(decl_declares_execution AguaCheckerSourceProgram fuel "decl_declares" "decl_declares_go" index key s values final checker_decl_declares_lookup checker_decl_declares_rows_lookup). Qed.
Print Assumptions checker_decl_declares.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerDeclDeclares.v').write_text(text)
 print('Generated exact original declaration-name lookup and read-only execution.')
if __name__=='__main__':main()
