#!/usr/bin/env python3
"""Bind exact free-variable, let and projection traversal to concrete fields."""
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
    indices = {name: i for i, (name, *_rest) in enumerate(functions)}
    selected = [('fvar', 'fvarTail "hoist_walk"'), ('let', 'letTail "hoist_walk"'),
                ('proj', 'projTail "hoist_note" "hoist_walk"')]
    parts = sorted({indices['hoist_' + name] // 32 for name, _ in selected})
    text = '''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistOtherCode AguaLHoistFvarTrace AguaLHoistOtherInvoke
 AguaCheckerHoistEffects AguaCheckerSourceProgram '''
    text += ' '.join(f'AguaCheckerSourcePart{part:03d}' for part in parts) + '''.
Import ListNotations X64Words AguaL AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistOtherCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
    for arm, tail in selected:
        name = 'hoist_' + arm
        text += f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{indices[name]:04d}=exactHoistOther({tail}).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some(exactHoistOther({tail})).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
    text += r'''Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_fvar_child fuel s key name ty index current target stack count limit values final:
 physicalExprView(heap s)key=Some(NodeFvar name ty)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_fvar"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists returned last,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))"hoist_walk"
  [ty;index;current;target;stack;count;limit]
  (pairState false(State(heap s)(localsInit[key;index;current;target;stack;count;limit])))=Ok(returned,last)/\
 values=[walkCount returned]/\final=State(heap last)(locals s).
Proof.
 intros View Run;pose proof(AguaLHoistOtherCode.fvar(heap s)key name ty View)as Field.
 pose proof(AguaLHoistFvarTrace.execution AguaCheckerSourceProgram fuel "hoist_fvar" "hoist_walk"
 s key index current target stack count limit values final checker_hoist_fvar_lookup Run)as Trace.
 rewrite Field in Trace;exact Trace.
Qed.
Theorem checker_hoist_let_children fuel s key ty value body index current target stack count limit values final:
 physicalExprView(heap s)key=Some(NodeLet ty value body)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_let"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists values1 after1 values2 after2 values3 after3,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))"hoist_walk"
  [ty;index;current;target;stack;count;limit]
  (pairState false(State(heap s)(localsInit[key;index;current;target;stack;count;limit])))=Ok(values1,after1)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))"hoist_walk"
  [value;index;current;target;stack;walkCount values1;limit]
  (setLoc after1 5(walkCount values1))=Ok(values2,after2)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))"hoist_walk"
  [body;index;current;target;stack;walkCount values2;limit]
  (setLoc after2 5(walkCount values2))=Ok(values3,after3)/\
 values=[walkCount values3]/\final=State(heap after3)(locals s)/\HoistFrame(heap s)(heap final).
Proof.
 intros View Run;destruct(AguaLHoistOtherCode.let_(heap s)key ty value body View)as[TypeField[Value Body]].
 pose proof(AguaLHoistOtherInvoke.let_execution AguaCheckerSourceProgram fuel "hoist_let" "hoist_walk"
 s key index current target stack count limit values final checker_hoist_let_lookup
 (fun args start returned last Call=>proj2(checker_hoist_source_frame "hoist_walk"(Nat.pred fuel)args start returned last
 checker_hoist_effects_hoist_walk_member Call))Run)as Trace.
 rewrite TypeField,Value,Body in Trace;exact Trace.
Qed.
Theorem checker_hoist_proj_children fuel s key name field child index current target stack count limit values final:
 physicalExprView(heap s)key=Some(NodeProj name field child)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_proj"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 exists firstValues middle secondValues last,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))"hoist_note"
  [name;index;current;target;stack;count]
  (pairState false(State(heap s)(localsInit[key;index;current;target;stack;count;limit])))=Ok(firstValues,middle)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))"hoist_walk"
  [child;index;current;target;stack;walkCount firstValues;limit]
  (setLoc middle 5(walkCount firstValues))=Ok(secondValues,last)/\
 values=[walkCount secondValues]/\final=State(heap last)(locals s)/\HoistFrame(heap s)(heap final).
Proof.
 intros View Run;destruct(AguaLHoistOtherCode.proj(heap s)key name field child View)as[Name Child].
 assert(Frame:forall called args start returned last,(called="hoist_note"\/called="hoist_walk")->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))called args start=Ok(returned,last)->HoistFrame(heap start)(heap last)).
 { intros called args start returned last Which Call.
   assert(Member:In called checkerHoistNames)by(destruct Which as[->| ->];[exact checker_hoist_effects_hoist_note_member|exact checker_hoist_effects_hoist_walk_member]).
   exact(proj2(checker_hoist_source_frame called(Nat.pred fuel)args start returned last Member Call)). }
 pose proof(AguaLHoistOtherInvoke.proj_execution AguaCheckerSourceProgram fuel "hoist_proj" "hoist_note" "hoist_walk"
 s key index current target stack count limit values final checker_hoist_proj_lookup Frame Run)as Trace.
 rewrite Name,Child in Trace;exact Trace.
Qed.
Print Assumptions checker_hoist_fvar_child.
Print Assumptions checker_hoist_let_children.
Print Assumptions checker_hoist_proj_children.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistOtherChildren.v').write_text(text)
    print('Generated exact free-variable/let/projection child-call correspondence.')


if __name__ == '__main__':
    main()
