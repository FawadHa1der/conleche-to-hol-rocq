#!/usr/bin/env python3
"""Specialize existence and exact values of finite parser decisions."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Existence and exact returned values for actual pinned finite parser callees.
    The checked ROM and numeric endpoint bounds are explicit; successful
    invocation is a conclusion rather than an assumption. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchTotal AguaLFrontBoolCode
 AguaLFrontBinderCode AguaLFrontMatchInvocation AguaLFrontSubBitCode AguaLFrontSubBitComplete
 AguaLFrontReadNatValue AguaLFrontReadNatInvocation AguaCheckerFrontLiterals
 AguaCheckerFrontObjectPrefix AguaCheckerFrontReadNatCode AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontMatchTotal AguaLFrontBoolCode
 AguaLFrontBinderCode AguaLFrontMatchInvocation AguaLFrontSubBitCode AguaLFrontSubBitComplete
 AguaLFrontReadNatValue AguaLFrontReadNatInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_match_lit_complete fuel s index offset count:
 U offset+U count<=Z.of_nat(List.length boolLiteralBytes) ->
 (Z.to_nat(U count)<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"match_lit"[index;offset;count]s=
 Ok([matchValue(heap s)boolLiteralBytes index offset count(W 0)],s).
Proof. apply match_complete;exact checker_match_lit_lookup. Qed.
Theorem checker_match_word_complete fuel s index offset count:
 U offset+U count<=Z.of_nat(List.length wordLiteralBytes) ->
 (Z.to_nat(U count)<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"match_word"[index;offset;count]s=
 Ok([matchValue(heap s)wordLiteralBytes index offset count(W 0)],s).
Proof. apply match_complete;exact checker_match_word_lookup. Qed.
Theorem checker_sub_bit_complete fuel s kind key:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"sub_bit"[kind;key]s=
 Ok([subBitValue(heap s)kind key],s).
Proof. apply sub_bit_complete;exact checker_sub_bit_lookup. Qed.
Theorem checker_read_nat_complete fuel s index ending:
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U ending-U index)<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"read_nat"[index;ending]s=
 Ok([readNatValue(heap s)index ending],s).
Proof. apply read_nat_invocation_complete;exact checker_read_nat_lookup. Qed.
Print Assumptions checker_read_nat_complete.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontDecisionCompletion.v').write_text(TEXT)
    print('Generated exact finite parser execution existence.')


if __name__ == '__main__':
    main()
