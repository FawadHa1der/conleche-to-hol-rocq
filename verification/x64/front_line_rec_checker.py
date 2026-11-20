#!/usr/bin/env python3
"""Compare the complete factored line_rec tree with the exact pinned artifact."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Exact whole line_rec syntax correspondence. This lemma checks the
    factoring only; full execution is established by separate branch proofs. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLFrontLineRecCode AguaCheckerSourceProgram AguaCheckerSourcePart028.
Import AguaL AguaLFrontLineRecCode.
Open Scope string_scope.
Theorem checker_line_rec_template:AguaCheckerSourceFn0922=exactLineRec.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_line_rec_lookup:lookup AguaCheckerSourceProgram "line_rec"=Some exactLineRec.
Proof. rewrite <-checker_line_rec_template;vm_compute;reflexivity. Qed.
Print Assumptions checker_line_rec_template.
Print Assumptions checker_line_rec_lookup.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned staged source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLineRecTemplates.v').write_text(TEXT)
 print('Generated exact whole line_rec command-tree comparison.')
if __name__=='__main__':main()
