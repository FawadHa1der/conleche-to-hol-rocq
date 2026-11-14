#!/usr/bin/env python3
"""Exact natural-list scanner and complete emitted object-field dispatch."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Complete pinned natural-list validator and all five sub_val
    branches, composed with the previously checked emitted callees. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontNatListCode
 AguaLFrontNatListTotal AguaLFrontNatListResult AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult
 AguaLFrontSourceSubVal ScanCursorNatList AguaCheckerFrontLiterals AguaCheckerFrontObjectPrefix
 AguaCheckerFrontDecimalLeaves AguaCheckerFrontSlotNat AguaCheckerFrontScanString AguaCheckerFrontUnescape
 AguaCheckerSourcePart046 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontNatListCode
 AguaLFrontNatListTotal AguaLFrontNatListResult AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult
 AguaLFrontSourceSubVal.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_nat_list_definition:AguaCheckerSourceFn1493=exactNatList "num_end".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_nat_list_lookup:lookup AguaCheckerSourceProgram "scan_nat_list"=Some(exactNatList "num_end").
Proof. rewrite <-checker_nat_list_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_nat_list_source fuel s index values final:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_nat_list"[index]s=Ok(values,final) ->
 values=encodeListWords(sourceListWords(ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U index)))) /\ final=s.
Proof.
 apply(nat_list_source_invoke AguaCheckerSourceProgram fuel "scan_nat_list" "num_end" "skip_digits");
 [exact checker_nat_list_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup].
Qed.
Theorem checker_sub_val_source fuel s position key value values final:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (key=W 56 ->Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_val"[position;key;value]s=Ok(values,final) ->
 values=[subValSource(heap s)position key value] /\ final=s.
Proof.
 apply(sub_val_source AguaCheckerSourceProgram fuel "sub_val" "scan_binder_info" "scan_bool" "scan_nat_list"
 "scan_string" "slot_nat" "match_word" "match_lit" "num_end" "skip_digits" "str_close" "has_escape" "unescape" "utf8_valid");
 [exact checker_sub_val_lookup|exact checker_scan_binder_lookup|exact checker_match_word_lookup|
 exact checker_scan_bool_lookup|exact checker_match_lit_lookup|exact checker_nat_list_lookup|
 exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|
 exact checker_scan_string_lookup|exact checker_scan_close_contract|exact checker_scan_has_contract|
 exact checker_scan_unescape_contract|exact checker_utf8_valid_contract].
Qed.
Print Assumptions checker_nat_list_source.
Print Assumptions checker_sub_val_source.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontSubValues.v').write_text(TEXT)
    print('Generated exact natural-list scanner and full sub_val source contracts.')


if __name__ == '__main__':
    main()
