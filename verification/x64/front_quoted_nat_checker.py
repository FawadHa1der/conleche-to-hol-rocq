#!/usr/bin/env python3
"""Specialize the exact quoted-numeric validator and its reached numeric payload conversion."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Pinned quoted-number scanner and reached payload conversion.
    Validation matches the source endpoint; the actual 18-digit sentinel
    policy of read_nat remains explicit in the separately returned word. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceSubEnd
 AguaLFrontQuotedNatCode AguaLFrontQuotedNatInvocation AguaLFrontSourceQuotedNat AguaLFrontSourceQuotedNatBounds
 AguaLFrontReadNatValue AguaLFrontReadNatInvocation AguaCheckerFrontDecimalLeaves AguaCheckerFrontReadNatCode
 AguaCheckerSourcePart046 AguaCheckerSourceProgram ScanCursorQuotedNat.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSourceSubEnd
 AguaLFrontQuotedNatCode AguaLFrontQuotedNatInvocation AguaLFrontSourceQuotedNat AguaLFrontSourceQuotedNatBounds
 AguaLFrontReadNatValue AguaLFrontReadNatInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_quoted_nat_definition:AguaCheckerSourceFn1496=exactQuotedNat "skip_digits".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_quoted_nat_lookup:lookup AguaCheckerSourceProgram "scan_quoted_nat"=Some(exactQuotedNat "skip_digits").
Proof. rewrite <-checker_quoted_nat_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram word byte U W add sub quotedNatValue.
Theorem checker_quoted_nat_complete fuel s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"scan_quoted_nat"[index]s=
 Ok([quotedNatValue(heap s)index],s).
Proof. apply(quoted_nat_complete AguaCheckerSourceProgram fuel "scan_quoted_nat" "skip_digits");
 [exact checker_quoted_nat_lookup|exact checker_skip_digits_lookup]. Qed.
Theorem checker_quoted_nat_source fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"scan_quoted_nat"[index]s=
 Ok([W(Z.of_nat(readerEnd(ScanCursorQuotedNat.scanQuotedNat(frontInput(heap s))(Z.to_nat(U index)))))],s).
Proof. intro Size;rewrite checker_quoted_nat_complete,quoted_nat_source by exact Size;reflexivity. Qed.
Theorem checker_quoted_nat_payload_complete fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->quotedNatValue(heap s)index<>W 0 ->
 (List.length(bytes(heap s)243)<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"read_nat"
 [add index(W 1);sub(quotedNatValue(heap s)index)(W 1)]s=
 Ok([readNatValue(heap s)(add index(W 1))(sub(quotedNatValue(heap s)index)(W 1))],s).
Proof.
 intros Size Nonzero Enough;destruct(quoted_value_bounds(heap s)index Size Nonzero)as[First Last].
 pose proof(U_range index)as Index.
 assert(Start:U(add index(W 1))=U index+1).
 { rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;lia. }
 assert(End:U(sub(quotedNatValue(heap s)index)(W 1))=U(quotedNatValue(heap s)index)-1).
 { rewrite sub_unsigned;change(U(W 1))with 1;apply Z.mod_small;lia. }
 apply read_nat_invocation_complete;[exact checker_read_nat_lookup|rewrite End;lia|].
 rewrite Start,End;apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;lia.
Qed.
Print Assumptions checker_quoted_nat_source.
Print Assumptions checker_quoted_nat_payload_complete.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontQuotedNat.v').write_text(TEXT)
    print('Generated exact quoted-numeric validation and complete reached payload read.')


if __name__ == '__main__':
    main()
