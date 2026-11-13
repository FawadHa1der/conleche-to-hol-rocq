#!/usr/bin/env python3
"""Check the pinned numeric-name append function including its actual growth body."""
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
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    i = next(i for i, f in enumerate(functions) if f[0] == 'nnum_push')
    text = fr'''(** Exact original numeric-name push, retaining fingerprint growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberSemanticPost AguaLArenaNumberCallDenotation AguaLArenaHandle
  AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberSemanticPost AguaLArenaNumberCallDenotation AguaLArenaHandle.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_nnum_push_definition : AguaCheckerSourceFn{i:04d}=completeNumberPush.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_nnum_push_lookup : lookup AguaCheckerSourceProgram "nnum_push"=Some completeNumberPush.
Proof. rewrite <-checker_nnum_push_definition; vm_compute; reflexivity. Qed.
Print Assumptions checker_nnum_push_lookup.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_nnum_push_persistent graph parent fuel state pre num j d values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameNumberStore (heap state) false (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  nameNumberProbe (heap state) (W 0) pre num=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nnum_push" [W 0;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 0)] /\ locals final=locals state /\
    NumberPost graph parent num (makeHandle (constructorSchema CNum) (W 0) (count (constructorSchema CNum) (heap state) (W 0))) (heap final).
Proof.
  intros Obs Parent Store Probe Run; eapply number_call_denotes_persistent;
    [exact Obs|exact Parent|exact Store|exact Probe|exact checker_nnum_push_lookup|exact Run].
Qed.
Theorem checker_nnum_push_scratch graph parent fuel state pre num j d values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameNumberStore (heap state) true (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  nameNumberProbe (heap state) (W 1) pre num=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nnum_push" [W 1;pre;num;j] state=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap state) (W 1)] /\ locals final=locals state /\
    NumberPost graph parent num (makeHandle (constructorSchema CNum) (W 1) (count (constructorSchema CNum) (heap state) (W 1))) (heap final).
Proof.
  intros Obs Parent Store Probe Run; eapply number_call_denotes_scratch;
    [exact Obs|exact Parent|exact Store|exact Probe|exact checker_nnum_push_lookup|exact Run].
Qed.
Print Assumptions checker_nnum_push_persistent.
Print Assumptions checker_nnum_push_scratch.
''' 
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNumberPush.v').write_text(text)
    print('Generated exact numeric-name push equation.')


if __name__ == '__main__':
    main()
