#!/usr/bin/env python3
"""Compare exact rule and declaration-list templates with pinned functions."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Exact pinned rule and object-list command trees. *)
From Stdlib Require Import Strings.String ZArith.ZArith.
From ConLeche Require Import AguaL AguaLFrontDeclCode AguaLFrontRuleSchema AguaLFrontObjectListCode AguaCheckerSourcePart046 AguaCheckerSourceProgram.
Import AguaL AguaLFrontDeclCode AguaLFrontRuleSchema AguaLFrontObjectListCode.
Open Scope string_scope.
Open Scope Z_scope.
Theorem checker_rule_template:AguaCheckerSourceFn1497=exactDecl "next_member" ruleFields 7.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_rule_lookup:lookup AguaCheckerSourceProgram "scan_rule"=Some(exactDecl "next_member" ruleFields 7).
Proof. rewrite <-checker_rule_template;vm_compute;reflexivity. Qed.
Theorem checker_rules_template:AguaCheckerSourceFn1498=exactObjectList "scan_rule".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_rules_lookup:lookup AguaCheckerSourceProgram "scan_rules"=Some(exactObjectList "scan_rule").
Proof. rewrite <-checker_rules_template;vm_compute;reflexivity. Qed.
Theorem checker_ind_ctors_template:AguaCheckerSourceFn1487=exactObjectList "scan_ind_ctor".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_ind_ctors_lookup:lookup AguaCheckerSourceProgram "scan_ind_ctors"=Some(exactObjectList "scan_ind_ctor").
Proof. rewrite <-checker_ind_ctors_template;vm_compute;reflexivity. Qed.
Theorem checker_ind_recs_template:AguaCheckerSourceFn1490=exactObjectList "scan_ind_rec".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_ind_recs_lookup:lookup AguaCheckerSourceProgram "scan_ind_recs"=Some(exactObjectList "scan_ind_rec").
Proof. rewrite <-checker_ind_recs_template;vm_compute;reflexivity. Qed.
Theorem checker_ind_types_template:AguaCheckerSourceFn1492=exactObjectList "scan_ind_type".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_ind_types_lookup:lookup AguaCheckerSourceProgram "scan_ind_types"=Some(exactObjectList "scan_ind_type").
Proof. rewrite <-checker_ind_types_template;vm_compute;reflexivity. Qed.
Print Assumptions checker_ind_recs_lookup.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hashlib.sha256((ROOT / 'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontObjectListTemplates.v').write_text(TEXT)
    print('Generated exact rule and object-list command comparisons.')


if __name__ == '__main__':
    main()
