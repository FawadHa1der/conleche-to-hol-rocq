#!/usr/bin/env python3
"""Check the complete read_nat packed/scalar AST against the pinned export."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''(** Exact actual read_nat definition, with both packed paths and scalar fallback. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import AguaL AguaLFrontReadNatCode AguaCheckerSourcePart043 AguaCheckerSourceProgram.
Import AguaL AguaLFrontReadNatCode.
Open Scope string_scope.
Theorem checker_read_nat_definition : AguaCheckerSourceFn1387=exactReadNat.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_read_nat_lookup : lookup AguaCheckerSourceProgram "read_nat"=Some exactReadNat.
Proof. rewrite <-checker_read_nat_definition;vm_compute;reflexivity. Qed.
Print Assumptions checker_read_nat_definition.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    a.output.mkdir(parents=True,exist_ok=True)
    (a.output/'AguaCheckerFrontReadNatCode.v').write_text(TEXT)
    print('Generated complete actual read_nat AST equality.')
if __name__=='__main__':main()
