#!/usr/bin/env python3
"""Specialize complete primitive declaration validators to the pinned artifact."""
import argparse
import hashlib
from grow_clear_checker import ROOT, SOURCE_SHA
from pathlib import Path

HEADER = r'''(** All nested calls and finite loops are constructed for the exact
    emitted axiom, theorem, opaque, constructor and former validators. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls AguaLFrontDeclPrimitiveSchemas AguaLFrontDeclInvocation
 AguaCheckerFrontDeclTemplates AguaCheckerFrontLiterals AguaCheckerFrontDecimalLeaves
 AguaCheckerFrontSlotNat AguaCheckerFrontSubValues AguaCheckerFrontMember AguaCheckerFrontKeyEnd
 AguaCheckerFrontValueAt AguaCheckerFrontKeyAt AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls AguaLFrontDeclPrimitiveSchemas AguaLFrontDeclInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
SCHEMAS = [
    ('axiom', 'axiomFields', 15, 'axiom_primitive'),
    ('thm', 'thmFields', 30, 'theorem_primitive'),
    ('opaque', 'opaqueFields', 62, 'opaque_primitive'),
    ('indCtor', 'indCtorFields', 252, 'constructor_primitive'),
    ('indType', 'indTypeFields', 2046, 'former_primitive'),
]
NAMES = {'indCtor': 'ind_ctor', 'indType': 'ind_type'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hashlib.sha256((ROOT / 'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    text = HEADER
    for label, fields, mask, _ in SCHEMAS:
        name = NAMES.get(label, label)
        text += f'''Theorem checker_decl_{label}_lookup:lookup AguaCheckerSourceProgram "scan_{name}"=Some(exactDecl "next_member" {fields} {mask}).
Proof. rewrite <-checker_{label}_template;vm_compute;reflexivity. Qed.
'''
    text += '''Local Opaque AguaCheckerSourceProgram.
Theorem checker_primitive_decl_program:PrimitiveDeclProgram AguaCheckerSourceProgram.
Proof.
 constructor;[exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|
 exact checker_scan_bool_lookup|exact checker_match_lit_lookup|exact checker_nat_list_lookup|
 exact checker_next_member_lookup|exact checker_key_end_lookup|exact checker_value_at_lookup|
 exact checker_skip_ws_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready].
Qed.
'''
    for label, fields, mask, primitive in SCHEMAS:
        name = NAMES.get(label, label)
        text += f'''Theorem checker_decl_{label}_complete s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(declInvokeFuel(heap s)index(declPrimitiveBudget(heap s))))
 "scan_{name}"[index]s=Ok(declValue primitiveDeclRead {fields} {mask}(heap s)index,s).
Proof.
 apply primitive_decl_complete;[exact checker_primitive_decl_program|exact {primitive}|exact checker_decl_{label}_lookup].
Qed.
Print Assumptions checker_decl_{label}_complete.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontDeclPrimitive.v').write_text(text)
    print('Generated five complete actual primitive declaration invocations.')


if __name__ == '__main__':
    main()
