#!/usr/bin/env python3
"""Compare the ordered common declaration template with nine pinned functions."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Exact command-tree comparisons for all ordinary and inductive declaration validators. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLFrontDeclCode AguaLFrontDeclSchemas AguaCheckerSourcePart046.
Import AguaLFrontDeclCode AguaLFrontDeclSchemas.
Open Scope string_scope.
Open Scope Z_scope.
Theorem checker_axiom_template:AguaCheckerSourceFn1481=exactDecl "next_member" axiomFields 15.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_def_template:AguaCheckerSourceFn1484=exactDecl "next_member" defFields 124.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_thm_template:AguaCheckerSourceFn1500=exactDecl "next_member" thmFields 30.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_opaque_template:AguaCheckerSourceFn1494=exactDecl "next_member" opaqueFields 62.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_quot_template:AguaCheckerSourceFn1495=exactDecl "next_member" quotFields 15.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_indCtor_template:AguaCheckerSourceFn1486=exactDecl "next_member" indCtorFields 252.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_indRec_template:AguaCheckerSourceFn1489=exactDecl "next_member" indRecFields 2046.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_indType_template:AguaCheckerSourceFn1491=exactDecl "next_member" indTypeFields 2046.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_indDecl_template:AguaCheckerSourceFn1488=exactDecl "next_member" indDeclFields 26.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions checker_indDecl_template.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontDeclTemplates.v').write_text(TEXT)
    print('Generated nine exact declaration template comparisons.')


if __name__ == '__main__':
    main()
