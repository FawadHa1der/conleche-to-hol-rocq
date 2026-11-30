#!/usr/bin/env python3
"""Prove original name_rec_pre recognizes exactly the decoded source recursor suffix."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLNameRecPrefixCode AguaLNameRecPrefix AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaHandleTagTable AguaLFrontNameMeaning AguaLNameRecPrefixCode AguaLNameRecPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_name_rec_prefix_definition:AguaCheckerSourceFn@REC@=exactNameRecPrefix arenaTagTable.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_name_rec_prefix_lookup:lookup AguaCheckerSourceProgram "name_rec_pre"=Some(exactNameRecPrefix arenaTagTable).
Proof. rewrite <-checker_name_rec_prefix_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_name_rec_prefix fuel s h name returned final:FrontNameMeaning(heap s)h name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_rec_pre"[h]s=Ok(returned,final)->
 final=s/\NameRecResult(heap s)name returned.
Proof. apply name_rec_prefix;exact checker_name_rec_prefix_lookup. Qed.
Print Assumptions checker_name_rec_prefix.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='name_rec_pre')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerNameRecPrefix.v').write_text(text)
 print('Generated original name_rec_pre exact source suffix and decoded parent proof.')
if __name__=='__main__':main()
