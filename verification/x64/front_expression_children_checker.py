#!/usr/bin/env python3
"""Bind exact expression child builders to real pinned table and constructor calls."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
HEADER='From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.\nFrom ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLArenaMemoLayout AguaLArenaMemoFindCode\n AguaLFrontNodeBinCode AguaLFrontNodeBinRun AguaLFrontNodeBinAccepted\n AguaLFrontNodeLetCode AguaLFrontNodeLetRun AguaLFrontNodeLetAccepted\n AguaLFrontNodeProjCode AguaLFrontNodeProjRun AguaLFrontNodeProjAccepted\n AguaLFrontNodeConstCode AguaLFrontNodeConstRun AguaLFrontNodeConstAccepted\n AguaCheckerFrontExpression AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead\n AguaCheckerSourceProgram @PARTS@.\nImport ListNotations X64Words AguaL AguaLCallReframe AguaLArenaMemoLayout AguaLArenaMemoFindCode\n AguaLFrontNodeBinCode AguaLFrontNodeBinRun AguaLFrontNodeBinAccepted\n AguaLFrontNodeLetCode AguaLFrontNodeLetRun AguaLFrontNodeLetAccepted\n AguaLFrontNodeProjCode AguaLFrontNodeProjRun AguaLFrontNodeProjAccepted\n AguaLFrontNodeConstCode AguaLFrontNodeConstRun AguaLFrontNodeConstAccepted.\nOpen Scope string_scope.\nOpen Scope Z_scope.\nUnset Implicit Arguments.\n'
DEFINITIONS={'node_bin': ('exactNodeBin "expr_get" "mk_app" "mk_lam" "mk_forall"', 'nodeBinRun', 'node_bin_run', '"expr_get" "mk_app" "mk_lam" "mk_forall"', 'tag a b'), 'node_let': ('exactNodeLet "expr_get" "mk_let"', 'nodeLetRun', 'node_let_run', '"expr_get" "mk_let"', 'a b c'), 'node_proj': ('exactNodeProj "name_get" "expr_get" "mk_proj"', 'nodeProjRun', 'node_proj_run', '"name_get" "expr_get" "mk_proj"', 'a b c'), 'node_const': ('exactNodeConst "name_get" "ls_put" "intern_ls" "intern_const"', 'nodeConstRun', 'node_const_run', '"name_get" "ls_put" "intern_ls" "intern_const"', 'a b')}
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 ids={n:next(i for i,f in enumerate(functions)if f[0]==n)for n in DEFINITIONS}
 text=HEADER.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({i//32 for i in ids.values()})))
 for name,(definition,model,theorem,callee,args)in DEFINITIONS.items():
  text+=f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{ids[name]:04d}={definition}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({definition}).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
 text+='Local Opaque AguaCheckerSourceProgram exec invoke.\n'
 for name,(definition,model,theorem,callee,args)in DEFINITIONS.items():
  argv=';'.join(args.split())
  text+=f'''Theorem checker_{name}_run fuel s {args}:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"{name}"[{argv}]s=
 {model} AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel){callee} {args} s.
Proof. apply {theorem};exact checker_{name}_lookup. Qed.
Print Assumptions checker_{name}_run.
'''
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontExpressionChildren.v').write_text(text)
 print('Generated exact binary, let, projection and constant node builders.')
if __name__=='__main__':main()
