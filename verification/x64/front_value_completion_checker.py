#!/usr/bin/env python3
"""Specialize constructed scan_string and complete value-field dispatch execution."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Constructed full actual scan_string and all sub_val branches.
    No successful parser or nested-helper invocation is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontBinderCode AguaLFrontBinderComplete
 AguaLFrontBoolCode AguaLFrontBoolComplete AguaLFrontNatListInvocationComplete AguaLFrontSlotNatComplete
 AguaLFrontSubValCode AguaLFrontSourceSubVal AguaLFrontSourceScanStringReadout AguaLFrontSourceStringInvocation
 AguaCheckerFrontScanString AguaCheckerFrontStringScan AguaCheckerFrontUnescape AguaCheckerFrontUtf8Char
 AguaCheckerFrontUtf8Valid AguaCheckerFrontEscape AguaCheckerFrontLiterals AguaCheckerFrontDecimalLeaves
 AguaCheckerFrontSlotNat AguaCheckerFrontObjectPrefix AguaCheckerFrontSubValues AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontBinderCode AguaLFrontBinderComplete
 AguaLFrontBoolCode AguaLFrontBoolComplete AguaLFrontNatListInvocationComplete AguaLFrontSlotNatComplete
 AguaLFrontSubValCode AguaLFrontSourceSubVal AguaLFrontSourceScanStringReadout AguaLFrontSourceStringInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram word byte U W eqb sourceScanString.
Theorem checker_scan_string_source_complete fuel s index:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(2*List.length(bytes(heap s)243)+5<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_string"[index]s=
 Ok([sourceScanString(heap s)index],s).
Proof.
 apply(scan_string_source_complete AguaCheckerSourceProgram fuel "scan_string" "str_close" "has_escape" "unescape"
 "utf8_valid" "utf8_char" "byte_in" "hex_val" "hex4" "hex3" "u_next");
 [exact checker_scan_string_lookup|exact checker_str_close_lookup|exact checker_has_escape_lookup|
 exact checker_unescape_lookup|exact checker_utf8_valid_lookup|exact checker_utf8_char_lookup|
 exact checker_byte_in_lookup|exact checker_hex_val_lookup|exact checker_hex4_lookup|exact checker_hex3_lookup|
 exact checker_u_next_lookup].
Qed.
Theorem checker_scan_string_source_finite s index:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(6+2*List.length(bytes(heap s)243)))"scan_string"[index]s=
 Ok([sourceScanString(heap s)index],s).
Proof. intro Size;apply checker_scan_string_source_complete;[exact Size|lia]. Qed.
Theorem checker_sub_val_body_exists fuel s:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(2*List.length(bytes(heap s)243)+16<fuel)%nat ->
 exists q t,step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
 (subValBody "scan_binder_info" "scan_bool" "scan_nat_list" "scan_string" "slot_nat")s=Ok(q,t).
Proof.
 intros Size Enough;destruct fuel as[|[|[|fuel]]];try lia.
 unfold subValBody;cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 1%nat)(W 5));cbn[step evalArgs evalE bind].
 - rewrite(binder_complete AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel))) "scan_binder_info" "match_word" s(locals s 2%nat)
   checker_scan_binder_lookup checker_match_word_lookup ltac:(lia)).
   cbn[bind step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl];eauto.
 - destruct(eqb(locals s 1%nat)(W 37));cbn[step evalArgs evalE bind].
   + rewrite(bool_complete AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel))) "scan_bool" "match_lit" s(locals s 2%nat)
     checker_scan_bool_lookup checker_match_lit_lookup ltac:(lia)).
     cbn[bind step evalC evalE evalCmp evalArgs setLocs setLoc locals Nat.eqb hd tl].
     match goal with |-context[if ?test then _ else _]=>destruct test end;
     cbn[bind step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl];eauto.
   + destruct(eqb(locals s 1%nat)(W 64));cbn[step evalArgs evalE bind].
     * rewrite(nat_list_complete AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel))) "scan_nat_list" "num_end" "skip_digits" s(locals s 2%nat)
       checker_nat_list_lookup checker_num_end_lookup checker_skip_digits_lookup ltac:(lia)ltac:(lia)).
       cbn[bind step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl];eauto.
     * destruct(eqb(locals s 1%nat)(W 56));cbn[step evalArgs evalE bind].
       -- rewrite(checker_scan_string_source_complete(Datatypes.S(Datatypes.S(Datatypes.S fuel)))s(locals s 2%nat)Size ltac:(lia)).
          cbn[bind step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl];eauto.
       -- rewrite(slot_nat_complete AguaCheckerSourceProgram fuel "slot_nat" "num_end" "skip_digits" s
          (locals s 0%nat)(locals s 2%nat)checker_slot_nat_lookup checker_num_end_lookup checker_skip_digits_lookup).
          cbn[bind step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl];eauto.
Qed.
Theorem checker_sub_val_exists fuel s position key value:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(2*List.length(bytes(heap s)243)+17<fuel)%nat ->
 exists values final,invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_val"[position;key;value]s=Ok(values,final).
Proof.
 intros Size Enough;destruct fuel as[|fuel];[lia|].
 destruct(checker_sub_val_body_exists fuel(State(heap s)(localsInit[position;key;value]))Size ltac:(cbn[heap];lia))as[q[t Body]].
 unfold invoke;rewrite checker_sub_val_lookup.
 change(exists values final,bind(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
 (subValBody "scan_binder_info" "scan_bool" "scan_nat_list" "scan_string" "slot_nat")(State(heap s)(localsInit[position;key;value])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 rewrite Body;cbn[bind];eauto.
Qed.
Theorem checker_sub_val_source_complete fuel s position key value:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(2*List.length(bytes(heap s)243)+17<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_val"[position;key;value]s=
 Ok([subValSource(heap s)position key value],s).
Proof.
 intros Size Enough;destruct(checker_sub_val_exists fuel s position key value Size Enough)as[values[final Run]].
 destruct(checker_sub_val_source fuel s position key value values final ltac:(lia)ltac:(intro;exact Size)Run)as[Values Final].
 subst;exact Run.
Qed.
Theorem checker_sub_val_source_finite s position key value:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(18+2*List.length(bytes(heap s)243)))"sub_val"[position;key;value]s=
 Ok([subValSource(heap s)position key value],s).
Proof. intro Size;apply checker_sub_val_source_complete;[exact Size|lia]. Qed.
Print Assumptions checker_scan_string_source_finite.
Print Assumptions checker_sub_val_source_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontValueCompletion.v').write_text(TEXT)
    print('Generated complete scan_string and sub_val execution with exact source results.')


if __name__ == '__main__':
    main()
