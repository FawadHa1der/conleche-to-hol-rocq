#!/usr/bin/env python3
"""Specialize complete actual numeric-list payload execution and physical endpoint bounds."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Pinned numeric-list payload reader. The actual loop, nested numeric
    calls, first-two stores and finite invocation are constructed. Validation
    and unbounded source-Nat payload correspondence remain separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontRecNatCode AguaLFrontRecNatInvocation
 AguaLFrontRecNatModelTotal AguaCheckerFrontDecimalLeaves AguaCheckerFrontReadNatCode
 AguaCheckerSourcePart043 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontRecNatCode AguaLFrontRecNatInvocation AguaLFrontRecNatModelTotal.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_rec_nat_definition:AguaCheckerSourceFn1399=exactRecNatList "num_end" "read_nat".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_rec_nat_lookup:lookup AguaCheckerSourceProgram "rec_nat_list"=Some(exactRecNatList "num_end" "read_nat").
Proof. rewrite <-checker_rec_nat_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram recNatValue.
Theorem checker_rec_nat_complete fuel s origin:
 (2*List.length(bytes(heap s)243)+4<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rec_nat_list"[origin]s=
 Ok(recNatValue(heap s)origin,s).
Proof.
 apply(rec_nat_complete AguaCheckerSourceProgram fuel "rec_nat_list" "num_end" "skip_digits" "read_nat");
 [exact checker_rec_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_read_nat_lookup].
Qed.
Theorem checker_rec_nat_finite s origin:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(5+2*List.length(bytes(heap s)243)))"rec_nat_list"[origin]s=
 Ok(recNatValue(heap s)origin,s).
Proof.
 apply(rec_nat_finite AguaCheckerSourceProgram "rec_nat_list" "num_end" "skip_digits" "read_nat");
 [exact checker_rec_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_read_nat_lookup].
Qed.
Theorem checker_rec_nat_endpoint s origin:
 List.length(recNatValue(heap s)origin)=3%nat /\(hd(W 0)(recNatValue(heap s)origin)<>W 0 ->
 U(add origin(W 1))<U(hd(W 0)(recNatValue(heap s)origin))<=U(len8(heap s)243)).
Proof. apply rec_nat_value_bounds. Qed.
Print Assumptions checker_rec_nat_finite.
Print Assumptions checker_rec_nat_endpoint.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontRecNat.v').write_text(TEXT)
    print('Generated complete numeric-list payload execution and endpoint bounds.')


if __name__ == '__main__':
    main()
