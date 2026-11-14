#!/usr/bin/env python3
"""Specialize complete actual braced scanner execution and physical endpoint bounds."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Complete finite execution of the pinned skip_braced function.
    The nesting counter retains its exact machine-word semantics. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontBracedCode AguaLFrontBracedInvocation
 AguaLFrontBracedModelTotal AguaCheckerFrontStringScan AguaCheckerSourcePart047 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontBracedCode AguaLFrontBracedInvocation AguaLFrontBracedModelTotal.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_skip_braced_definition:AguaCheckerSourceFn1504=exactSkipBraced "str_close".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_skip_braced_lookup:lookup AguaCheckerSourceProgram "skip_braced"=Some(exactSkipBraced "str_close").
Proof. rewrite <-checker_skip_braced_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram bracedValue.
Theorem checker_skip_braced_complete fuel s index depth:
 (2*List.length(bytes(heap s)243)+1<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"skip_braced"[index;depth]s=
 Ok(bracedValue(heap s)index depth,s).
Proof. apply(braced_complete AguaCheckerSourceProgram fuel "skip_braced" "str_close");
 [exact checker_skip_braced_lookup|exact checker_str_close_lookup]. Qed.
Theorem checker_skip_braced_finite s index depth:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(2+2*List.length(bytes(heap s)243)))"skip_braced"[index;depth]s=
 Ok(bracedValue(heap s)index depth,s).
Proof. apply(braced_finite AguaCheckerSourceProgram "skip_braced" "str_close");
 [exact checker_skip_braced_lookup|exact checker_str_close_lookup]. Qed.
Theorem checker_skip_braced_endpoint s index depth:
 List.length(bracedValue(heap s)index depth)=1%nat /\(hd(W 0)(bracedValue(heap s)index depth)<>W 0 ->
 U index<U(hd(W 0)(bracedValue(heap s)index depth))<=U(len8(heap s)243)).
Proof. apply braced_value_bounds. Qed.
Print Assumptions checker_skip_braced_finite.
Print Assumptions checker_skip_braced_endpoint.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontBraced.v').write_text(TEXT)
    print('Generated complete braced scanner execution and endpoint bounds.')


if __name__ == '__main__':
    main()
