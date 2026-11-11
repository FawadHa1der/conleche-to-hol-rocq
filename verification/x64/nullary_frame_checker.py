#!/usr/bin/env python3
"""Compute real source write footprints for each nullary three-function family."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program

ROOT = Path(__file__).resolve().parents[2]
SOURCE_SHA = '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source program changed')
    _, functions = read_program(source)
    families = [('zero', 8, 9, 8), ('nanon', 33, 34, 34)]
    indices = {name: i for i, (name, *_rest) in enumerate(functions)}
    used = [indices[n] for family, *_ in families for n in [family+'_find', family+'_push', 'intern_'+family]]
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j//32 for j in used}))
    text = f'''(** Real source write-effect checks, including growth and all callees. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaProtectedMemory AguaLProtectedWrites
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaNullaryFind AguaLArenaNullaryInternModel
  AguaLArenaProtectedObservations AguaLArenaNullaryStorage
  AguaCheckerSourceProgram AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern {parts}.
Import ListNotations X64Words AguaL AguaLArenaProtectedMemory AguaLProtectedWrites AguaLArenaHandle
  AguaLArenaSchemas AguaLArenaNullaryFind AguaLArenaNullaryInternModel
  AguaLArenaProtectedObservations AguaLArenaNullaryStorage.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for family, ra, sa, ca in families:
        names = [family+'_find', family+'_push', 'intern_'+family]
        text += f'Definition checker_{family}_calls name := '+ ' || '.join(f'String.eqb name "{n}"' for n in names)+'.\n'
        for name in names:
            text += f'''Theorem checker_{name}_write_check :
  storeWrites {ra} {sa} (W {ca}) checker_{family}_calls (body AguaCheckerSourceFn{indices[name]:04d})=true.
Proof. vm_compute; reflexivity. Qed.
'''
        text += f'''Theorem checker_{family}_store_program :
  StoreProgram {ra} {sa} (W {ca}) checker_{family}_calls AguaCheckerSourceProgram.
Proof.
  intros name fd Checked Lookup; unfold checker_{family}_calls in Checked.
  rewrite !orb_true_iff in Checked; destruct Checked as [[Find|Push]|Intern].
'''
        for case, name in zip(['Find', 'Push', 'Intern'], names):
            text += f'''  - apply String.eqb_eq in {case}; subst name; rewrite checker_{name}_lookup in Lookup.
    injection Lookup as Same; subst fd; rewrite <-checker_{name}_definition; exact checker_{name}_write_check.
'''
        text += f'''Qed.
Theorem checker_{family}_family_frame fuel name args s values final :
  checker_{family}_calls name=true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) name args s=Ok (values,final) ->
  StoreFrame {ra} {sa} (W {ca}) (heap s) (heap final).
Proof.
  intros Allowed Run; apply call_store_frame with (calls:=checker_{family}_calls)
    (p:=AguaCheckerSourceProgram) (fuel:=fuel) (name:=name) (args:=args) (s:=s) (values:=values) (t:=final);
    [discriminate|discriminate|exact checker_{family}_store_program|exact Allowed|exact Run].
Qed.
Theorem checker_intern_{family}_frame fuel s values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_{family}" [] s=Ok (values,final) ->
  StoreFrame {ra} {sa} (W {ca}) (heap s) (heap final).
Proof. apply checker_{family}_family_frame; reflexivity. Qed.
Print Assumptions checker_intern_{family}_frame.
'''
    for family, constructor, node, key, derived, persistent, scratch, oldpart, transport, rest in [
        ('zero', 'CZero', 'zeroNode', 'ZeroNode', 'DZ', 'zp', 'zs', 'Zero', 'zero', "(zp:=zp) (zs:=zs)"),
        ('nanon', 'CAnon', 'anonNode', 'AnonNode', 'DA', 'ap', 'ass', 'Anon', 'anon', "(ap:=ap) (ass:=ass)")]:
        newstate = "persistent' scratch' ap ass" if family == 'zero' else "zp zs persistent' scratch'"
        text += fr'''Theorem checker_intern_{family}_storage DZ DA fuel state on zp zs ap ass values final dd :
  NullaryStorage DZ DA (heap state) on zp zs ap ass ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_{family}" [] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\
    let '(h,persistent',scratch'):=nullaryInternModel {node} {derived} (constructorKind {constructor})
      (constructorSchema {constructor}) {key} dd on {persistent} {scratch} in
    decode value=h /\ NullaryStorage DZ DA (heap final) on {newstate}.
Proof.
  intros Storage Run; pose proof Storage as [_ [_ [_ [Zero Anon]]]].
  destruct (checker_intern_{family}_correct {derived} fuel state on {persistent} {scratch} values final dd {oldpart} Run)
    as [Locals [value [Values Correct]]].
  split; [exact Locals|exists value; split; [exact Values|]].
  destruct (nullaryInternModel {node} {derived} (constructorKind {constructor}) (constructorSchema {constructor})
    {key} dd on {persistent} {scratch}) as [[h persistent'] scratch'] eqn:Model.
  destruct Correct as [Decoded Updated]; split; [exact Decoded|].
  apply nullary_storage_{transport} with (m:=heap state) {rest};
    [exact Storage|exact (checker_intern_{family}_frame fuel state values final Run)|exact Updated].
Qed.
Print Assumptions checker_intern_{family}_storage.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerNullaryFrame.v').write_text(text)
    print('Generated actual zero/nanon source effect certificates and physical frame theorems.')


if __name__ == '__main__':
    main()
