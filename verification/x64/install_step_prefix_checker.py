#!/usr/bin/env python3
"""Bind the original install_step invocation prefix without call assumptions."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    _, functions = read_program(source)
    index = next(i for i, f in enumerate(functions) if f[0] == 'install_step')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInstallStepPrefix
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLInstallStepPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_install_step_definition:
 AguaCheckerSourceFn{index:04d}=stepFunction "tbl_cnt" "flush_caches" "scratch_enter" "install_step_go" "is_none" "is_some".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_install_step_lookup:
 lookup AguaCheckerSourceProgram "install_step"=
 Some(stepFunction "tbl_cnt" "flush_caches" "scratch_enter" "install_step_go" "is_none" "is_some").
Proof. rewrite <-checker_install_step_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_install_step_prefix fuel index accumulator s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step"[index;accumulator]s=Ok(values,final)->
 exists k countedValues counted flushedValues flushed scratchValues opened actionValues actionFinal,
 fuel=Datatypes.S k/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"tbl_cnt"[](State(heap s)(localsInit[index;accumulator]))=Ok(countedValues,counted)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"flush_caches"[](setLocs counted[2%nat]countedValues)=Ok(flushedValues,flushed)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"scratch_enter"[](setLocs flushed[6%nat]flushedValues)=Ok(scratchValues,opened)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"install_step_go"[index;accumulator](setLocs opened[6%nat]scratchValues)=Ok(actionValues,actionFinal).
Proof.
 intro Run;exact(AguaLInstallStepPrefix.execution AguaCheckerSourceProgram fuel "install_step" "tbl_cnt" "flush_caches"
  "scratch_enter" "install_step_go" "is_none" "is_some" index accumulator s values final checker_install_step_lookup Run).
Qed.
Print Assumptions checker_install_step_prefix.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerInstallStepPrefix.v').write_text(text)
    print('Generated literal installer prefix; source-only, not compiled.')


if __name__ == '__main__':
    main()
