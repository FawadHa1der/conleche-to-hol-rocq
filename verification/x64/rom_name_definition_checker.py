#!/usr/bin/env python3
"""Identify the original recursive name decoder and reserved-pin vector loop."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);ids={name:next(i for i,f in enumerate(functions)if f[0]==name)for name in ['rom_name','rom_names_to']}
 parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({idx//32 for idx in ids.values()}))
 text=f'''From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLRomNameCode AguaCheckerSourceProgram {parts}.
Import ListNotations AguaL AguaLRomNameCode.
Open Scope string_scope.
Unset Implicit Arguments.
'''
 for name,term in [('rom_name','exactRomName "rom_name" "intern_nanon" "rom_u64" "rom_put" "intern_nstr" "intern_nnum"'),('rom_names_to','exactRomNames "rom_names_to" "rom_name"')]:
  text+=f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{ids[name]:04d}={term}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({term}).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
Print Assumptions checker_{name}_lookup.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNameDefinition.v').write_text(text)
 print('Generated exact original recursive name and pin-vector loop identities.')
if __name__=='__main__':main()
