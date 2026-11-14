#!/usr/bin/env python3
"""Specialize actual constant/string record payloads and required-field provenance."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Exact source constant/string constructors and stored pointer/span
    provenance from actual pinned sub_rec calls. Required fields prove presence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes AguaLFrontSourceStringSpanDecoded AguaCheckerFrontStringSource
 AguaLFrontSourceConstantPayload AguaLFrontSourceConstantRecord
 AguaLFrontSourceStringPayload AguaLFrontSourceStringRecord
 AguaCheckerFrontSubRecordSource AguaCheckerSourceProgram Scan ScanTypes ScanCursorResult ScanCursorConstExpr ScanCursorStrName.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes AguaLFrontSourceStringSpanDecoded
 AguaLFrontSourceConstantPayload AguaLFrontSourceConstantRecord
 AguaLFrontSourceStringPayload AguaLFrontSourceStringRecord ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_record_constant fuel s origin endpoint spare0 pointer spare2 name final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W 9;W 3]s=Ok([endpoint;spare0;pointer;spare2;name],final) ->
 endpoint<>W 0 ->name<>W 18446744073709551615 ->
 exists levels ending,ScanCursorConstExpr.scanConstExpr(frontInput(heap s))(Z.to_nat(U origin))=
  Success(ERConst(Z.to_nat(U name))levels)ending /\ endpoint=W(Z.of_nat ending)/\
  ListPointer(heap s)pointer levels/\final=s.
Proof.
 intros Size Run Nonzero Name.
 destruct(checker_sub_record_source fuel s origin kConst 3[endpoint;spare0;pointer;spare2;name]final Size ltac:(lia)Run)
  as[Values Same].
 destruct(constant_record(heap s)(Z.to_nat(U origin))endpoint spare0 pointer spare2 name
  ltac:(lia)(eq_sym Values)Nonzero Name)as[levels[ending[Read[End Pointer]]]].
 exists levels,ending;repeat split;assumption.
Qed.
Theorem checker_record_string fuel s origin endpoint pre first last spare final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"
 [origin;W 56;W 3]s=Ok([endpoint;pre;first;last;spare],final) ->
 endpoint<>W 0 ->pre<>W 18446744073709551615 ->
 exists text ending,ScanCursorStrName.scanStrName(frontInput(heap s))(Z.to_nat(U origin))=
  Success(NRStr(Z.to_nat(U pre))text)ending /\ endpoint=W(Z.of_nat ending)/\
  StringSpan(heap s)first last text/\final=s.
Proof.
 intros Size Run Nonzero Pre.
 destruct(checker_sub_record_source fuel s origin kStr 3[endpoint;pre;first;last;spare]final Size ltac:(lia)Run)
  as[Values Same].
 destruct(string_record(heap s)(Z.to_nat(U origin))endpoint pre first last spare
  ltac:(lia)(eq_sym Values)Nonzero Pre)as[text[ending[Read[End Span]]]].
 exists text,ending;repeat split;assumption.
Qed.
Theorem checker_record_string_pool recordFuel putFuel s origin endpoint pre first last spare checked values final:
 PoolOK(heap s) ->Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram recordFuel)"sub_rec"
 [origin;W 56;W 3]s=Ok([endpoint;pre;first;last;spare],checked) ->
 endpoint<>W 0 ->pre<>W 18446744073709551615 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"str_put_esc"
 [first;last]checked=Ok(values,final) ->
 exists text ending count,checked=s /\
 ScanCursorStrName.scanStrName(frontInput(heap s))(Z.to_nat(U origin))=
  Success(NRStr(Z.to_nat(U pre))text)ending /\ endpoint=W(Z.of_nat ending)/\
 values=[poolTop(heap s);count]/\Scan.validUTF8 text=true /\U count=Z.of_nat(List.length text)/\
 namePoolBytes(heap final)(poolTop(heap s))count=text /\PoolOK(heap final)/\
 PoolPrefixAgree(heap s)(heap final)(poolTop(heap s)).
Proof.
 intros OK Size Record Nonzero Pre Put.
 destruct(checker_record_string recordFuel s origin endpoint pre first last spare checked Size Record Nonzero Pre)
 as[text[ending[Read[End[Span Same]]]]];subst checked.
 destruct(string_span_decoded(heap s)first last text Size Span)as[Decoded Valid].
 destruct(checker_str_put_source_output putFuel s first last values final OK Put)
 as[count[output[Values[Written[Count[Bytes[Final Frame]]]]]]].
 rewrite Decoded in Written;injection Written as Same;subst output.
 exists text,ending,count;repeat first[assumption|reflexivity|split].
Qed.
Print Assumptions checker_record_string_pool.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontRecordSpans.v').write_text(TEXT)
    print('Generated concrete source constant/string record payload correspondence.')


if __name__ == '__main__':
    main()
