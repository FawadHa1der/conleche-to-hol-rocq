#!/usr/bin/env python3
"""Exact emitted sub_rec and complete finite operational execution."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned sub_rec invocation. Both memory-specific reader
    interfaces are discharged by the earlier concrete scanner theorems. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSubRecordCode AguaLFrontSubRecordContracts
 AguaLFrontSubRecordExecution AguaLFrontSourceSubVal AguaLFrontSourceSubRecordContract
 AguaCheckerFrontSubValues AguaCheckerFrontLiterals AguaCheckerFrontObjectPrefix AguaCheckerFrontMember
 AguaCheckerFrontKeyEnd AguaCheckerFrontValueAt AguaCheckerFrontKeyAt AguaCheckerFrontDecimalLeaves
 AguaCheckerFrontSlotNat AguaCheckerFrontReadNatCode AguaCheckerFrontReadNat AguaCheckerFrontScanString AguaCheckerFrontUnescape
 AguaCheckerSourcePart049 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontSubRecordCode AguaLFrontSubRecordContracts
 AguaLFrontSubRecordExecution AguaLFrontSourceSubVal AguaLFrontSourceSubRecordContract.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_sub_record_definition:AguaCheckerSourceFn1593=
 exactSubRecord "next_member" "sub_bit" "sub_val" "read_nat".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_sub_record_lookup:lookup AguaCheckerSourceProgram "sub_rec"=
 Some(exactSubRecord "next_member" "sub_bit" "sub_val" "read_nat").
Proof. rewrite <-checker_sub_record_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_sub_record_member m:Z.of_nat(List.length(bytes m 243))<wordModulus ->
 SubMemberContract AguaCheckerSourceProgram "next_member" m.
Proof.
 apply(sub_member_contract AguaCheckerSourceProgram "next_member" "key_end" "value_at" "skip_ws" "key_at" m);
 [exact checker_next_member_lookup|exact checker_key_end_lookup|exact checker_value_at_lookup|
 exact checker_skip_ws_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready].
Qed.
Theorem checker_sub_record_value m:Z.of_nat(List.length(bytes m 243))+4<wordModulus ->
 SubValueContract AguaCheckerSourceProgram "sub_val" m(subValSource m).
Proof.
 apply(sub_value_source_contract AguaCheckerSourceProgram "sub_val" "scan_binder_info" "scan_bool" "scan_nat_list"
 "scan_string" "slot_nat" "match_word" "match_lit" "num_end" "skip_digits" "str_close" "has_escape" "unescape" "utf8_valid" m);
 [exact checker_sub_val_lookup|exact checker_scan_binder_lookup|exact checker_match_word_lookup|
 exact checker_scan_bool_lookup|exact checker_match_lit_lookup|exact checker_nat_list_lookup|
 exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|
 exact checker_scan_string_lookup|exact checker_scan_close_contract|exact checker_scan_has_contract|
 exact checker_scan_unescape_contract|exact checker_utf8_valid_contract].
Qed.
Theorem checker_sub_record_execution fuel s origin kind required values final:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_rec"[origin;kind;required]s=Ok(values,final) ->
 subRecordModel fuel(subValSource(heap s))(heap s)origin kind required=Some values /\ final=s.
Proof.
 intro Size;apply(sub_record_invoke AguaCheckerSourceProgram fuel "sub_rec" "next_member" "sub_bit" "sub_val" "read_nat"
 (heap s)(subValSource(heap s))s origin kind required values final);
 [exact checker_sub_record_lookup|apply checker_sub_record_member;lia|exact checker_sub_bit_lookup|
 apply checker_sub_record_value;exact Size|exact checker_read_nat_lookup|reflexivity].
Qed.
Print Assumptions checker_sub_record_value.
Print Assumptions checker_sub_record_execution.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontSubRecord.v').write_text(TEXT)
    print('Generated exact sub_rec comparison and complete concrete finite execution.')


if __name__ == '__main__':
    main()
