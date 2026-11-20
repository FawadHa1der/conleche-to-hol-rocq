#!/usr/bin/env python3
"""Check exact expression ID function footprints in the pinned staged artifact."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
NAMES = ['expr_get', 'expr_fresh', 'expr_put', 'esp_find', 'esp_put']

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    _,functions=read_program(source)
    ids={n:next(i for i,f in enumerate(functions) if f[0]==n) for n in NAMES}
    parts=' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({i//32 for i in ids.values()}))
    names=';'.join('"'+n+'"' for n in NAMES)
    text=f'''(** Actual dense/sparse ID functions preserve the initialized arena state.
    Every footprint certificate below computes on the pinned source body. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaNameLevelState AguaLFrontExprIdFrame AguaLFrontExprIdEffects
  AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLFrontExprIdFrame AguaLFrontExprIdEffects.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerFrontExprIdNames := [{names}].
Definition checkerFrontExprIdCalls name := existsb (String.eqb name) checkerFrontExprIdNames.
'''
    for name in NAMES:
        text+=f'''Theorem checker_{name}_frame_lookup : lookup AguaCheckerSourceProgram "{name}"=Some AguaCheckerSourceFn{ids[name]:04d}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_footprint : frontExprIdSafeb checkerFrontExprIdCalls (body AguaCheckerSourceFn{ids[name]:04d})=true.
Proof. vm_compute; reflexivity. Qed.
'''
    text+='''Local Opaque AguaCheckerSourceProgram.
Theorem checker_front_expr_id_closed : FrontExprIdClosed checkerFrontExprIdCalls AguaCheckerSourceProgram.
Proof.
  intros name fd Allowed Lookup;unfold checkerFrontExprIdCalls in Allowed;
    apply existsb_exists in Allowed as [selected [Inside Equal]];
    apply String.eqb_eq in Equal;subst name.
  unfold checkerFrontExprIdNames in Inside;cbn [In] in Inside.
'''
    pattern='Impossible'
    for _ in NAMES:pattern='[Equal|'+pattern+']'
    text+='  destruct Inside as '+pattern+'.\n'
    for name in NAMES:
        text+=f'''  - subst selected;rewrite checker_{name}_frame_lookup in Lookup;injection Lookup as Same;subst fd;exact checker_{name}_footprint.
'''
    text+='''  - contradiction.
Qed.
Theorem checker_front_expr_id_frame name fuel args state values final :
  In name checkerFrontExprIdNames ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) name args state=Ok(values,final) ->
  locals final=locals state /\\ FrontExprIdFrame (heap state) (heap final).
Proof.
  intros Member Run;eapply (front_expr_id_invoke_frame checkerFrontExprIdCalls);[exact checker_front_expr_id_closed| |exact Run].
  unfold checkerFrontExprIdCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl].
Qed.
Theorem checker_front_expr_id_state name fuel args state values final names levels :
  In name checkerFrontExprIdNames -> NameLevelState names levels (heap state) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) name args state=Ok(values,final) ->
  locals final=locals state /\\ NameLevelState names levels (heap final).
Proof.
  intros Member Initial Run;destruct (checker_front_expr_id_frame name fuel args state values final Member Run) as [Locals Frame].
  split;[exact Locals|exact (front_expr_id_shared_state names levels _ _ Frame Initial)].
Qed.
Print Assumptions checker_front_expr_id_closed.
Print Assumptions checker_front_expr_id_state.
'''
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontExprIdEffects.v').write_text(text)
    print('Generated five actual expression ID function footprint certificates.')
if __name__=='__main__':main()
