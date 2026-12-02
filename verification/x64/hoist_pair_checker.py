#!/usr/bin/env python3
"""Bind the original pair hoist arms to their physical child-call traces."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    selected = [('app', True, 4, 'NodeApp', 'application'),
                ('lam', False, 27, 'NodeLam', 'lambda'),
                ('forall', False, 29, 'NodeForall', 'forall_')]
    indices = {name: i for i, (name, *_rest) in enumerate(functions)}
    parts = sorted({indices['hoist_' + name] // 32 for name, *_rest in selected})
    text = '''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistPairInvoke
 AguaCheckerHoistEffects AguaCheckerSourceProgram '''
    text += ' '.join(f'AguaCheckerSourcePart{part:03d}' for part in parts) + '''.
Import ListNotations X64Words AguaL AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistPairInvoke.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
    for arm, wide, array, _node, _payload in selected:
        name = 'hoist_' + arm
        literal = str(wide).lower()
        text += f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{indices[name]:04d}=exactHoistPair {literal} {array} "hoist_walk".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some(exactHoistPair {literal} {array} "hoist_walk").
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
    text += 'Local Opaque AguaCheckerSourceProgram exec invoke U W.\n'
    for arm, wide, array, node, payload in selected:
        name = 'hoist_' + arm
        literal = str(wide).lower()
        text += rf'''Theorem checker_{name}_children fuel s key left right index current target stack count limit values final:
 physicalExprView(heap s)key=Some({node} left right)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{name}"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists firstValues middle secondValues last,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))"hoist_walk"
  [left;index;current;target;stack;count;limit]
  (pairState {literal}(State(heap s)(localsInit[key;index;current;target;stack;count;limit])))=Ok(firstValues,middle)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))"hoist_walk"
  [right;index;current;target;stack;walkCount firstValues;limit]
  (setLoc middle 5(walkCount firstValues))=Ok(secondValues,last)/\
 values=[walkCount secondValues]/\final=State(heap last)(locals s)/\HoistFrame(heap s)(heap final).
Proof.
 intros View Run;destruct(AguaLHoistPairCode.{payload}(heap s)key left right View)as[Left Right].
 pose proof(AguaLHoistPairInvoke.execution AguaCheckerSourceProgram fuel "{name}" {literal} {array} "hoist_walk"
 s key index current target stack count limit values final checker_{name}_lookup ltac:(lia)ltac:(discriminate)
 (fun args start returned last Call=>proj2(checker_hoist_source_frame "hoist_walk"(Nat.pred fuel)args start returned last
 checker_hoist_effects_hoist_walk_member Call))Run)as Trace.
 rewrite Left,Right in Trace;exact Trace.
Qed.
Print Assumptions checker_{name}_children.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistPairChildren.v').write_text(text)
    print('Generated exact application/lambda/forall child-call correspondence.')


if __name__ == '__main__':
    main()
