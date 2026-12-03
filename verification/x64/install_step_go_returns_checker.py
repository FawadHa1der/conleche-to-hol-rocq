#!/usr/bin/env python3
"""Derive the actual install_step_go result protocol from original execution."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLInstallStepGoCode
 AguaLInstallResultShape AguaLInstallDispatchShape AguaCheckerSourceProgram AguaCheckerInstallStepGoEntry.
Import ListNotations X64Words X64CompilerBin AguaL AguaLInstallStepGoCode AguaLInstallResultShape.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_install_step_go_returns fuel index accumulator s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"[index;accumulator]s=Ok(values,final)->
 exists result pending,values=[result;W 0;W 0]\/values=[result;W 1;pending].
Proof.
 intro Run;destruct(checker_install_step_go_entry fuel index accumulator s values final Run)
 as(k & resetValues & reset & tag & rawName & signal & last & Fuel & Reset & Tag & Name & Dispatch & Values & Final).
 destruct(AguaLInstallDispatchShape.execution AguaCheckerSourceProgram k "pin_in" "check_decl" "install_value"
  (setLoc(setLoc(setLocs reset[6%nat]resetValues)2 tag)3(evalBin BAnd rawName(W 4294967295)))signal last Dispatch)
 as[result[pending[Signal|Signal]]];subst signal;cbn[retVal]in Values;
 exists result,pending;[left|right];exact Values.
Qed.
Print Assumptions checker_install_step_go_returns.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert hashlib.sha256((ROOT / 'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() == SOURCE_SHA
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerInstallStepGoReturns.v').write_text(TEXT)
    print('Generated actual installation dispatcher result protocol; not compiled.')


if __name__ == '__main__':
    main()
