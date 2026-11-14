#!/usr/bin/env python3
"""Verify the exact classifier dispatcher and its source/terminator composition."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''(** Complete actual key_at source refinement and key_end call composition. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyGroups AguaLFrontKeyDispatchCode
 AguaLFrontSourceKeyExecution AguaLFrontKeyOracle ScanFastKey AguaCheckerFrontKeyGroups AguaCheckerFrontKeyEnd
 AguaCheckerSourcePart027 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyGroups AguaLFrontKeyDispatchCode
 AguaLFrontSourceKeyExecution AguaLFrontKeyOracle.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_key_at_definition : AguaCheckerSourceFn0870=frontKeyAt.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_key_at_lookup : lookup AguaCheckerSourceProgram "key_at"=Some frontKeyAt.
Proof. rewrite <-checker_key_at_definition;vm_compute;reflexivity. Qed.
Theorem checker_key_groups_ready : groupsReady AguaCheckerSourceProgram frontKeyGroups.
Proof.
 apply front_groups_ready;[exact checker_key_group1_lookup|exact checker_key_group2_lookup|
 exact checker_key_group3_lookup|exact checker_key_group4_lookup|exact checker_key_group5_lookup|
 exact checker_key_group6_lookup].
Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_key_at_source fuel s index count values final :
 (Z.to_nat(U index)+1+Z.to_nat(U count)<List.length(frontInput(heap s)))%nat ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"key_at"[index;count]s=Ok(values,final) ->
 values=[W(Z.of_nat(keyCode(ScanFastKey.keyAt(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U count)))))] /\ final=s.
Proof. apply key_at_source_invoke;[exact checker_key_at_lookup|exact checker_key_groups_ready]. Qed.
Theorem checker_key_end_classifier_sequence keyFuel classifyFuel s index ending after values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus -> U index<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram keyFuel)"key_end"[add index(W 1)]s=Ok([ending],after) -> ending<>W 0 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram classifyFuel)"key_at"
 [index;sub ending(add index(W 1))]after=Ok(values,final) ->
 values=[W(Z.of_nat(keyCode(ScanFastKey.keyAt(frontInput(heap s))(Z.to_nat(U index))
  (Z.to_nat(U(sub ending(add index(W 1))))))))] /\ final=s.
Proof.
 apply(key_end_classifier_sequence AguaCheckerSourceProgram keyFuel classifyFuel "key_end" "key_at");
 [exact checker_key_end_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready].
Qed.
Print Assumptions checker_key_at_definition.
Print Assumptions checker_key_at_source.
Print Assumptions checker_key_end_classifier_sequence.
'''


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    a = p.parse_args()
    source = ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    a.output.mkdir(parents=True, exist_ok=True)
    (a.output/'AguaCheckerFrontKeyAt.v').write_text(TEXT)
    print('Generated exact key_at dispatcher, source classifier and key-end call sequence.')


if __name__ == '__main__':
    main()
