#!/usr/bin/env python3
"""Literal sub_bit/sub_val and next_member to source object-prefix linkage."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''(** Pinned emitted field-mask dispatch and ordinary numeric field calls,
    joined to the actual next_member/source object-loop factorization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL ScanTypes ScanCursorObject AguaLFrontInputList
 AguaLFrontSubBitCode AguaLFrontSubBitValue AguaLFrontSubValCode AguaLFrontSubValNumeric
 AguaLFrontSourceSubBit AguaLFrontSourceSubValNumeric AguaLFrontSourceSlotNat
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember AguaLFrontSourceMemberInvocation
 AguaCheckerFrontMember AguaCheckerFrontSlotNat AguaCheckerFrontDecimalLeaves
 AguaCheckerFrontKeyEnd AguaCheckerFrontValueAt AguaCheckerFrontKeyAt
 AguaCheckerSourcePart049 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL ScanTypes ScanCursorObject AguaLFrontInputList
 AguaLFrontSubBitCode AguaLFrontSubBitValue AguaLFrontSubValCode AguaLFrontSubValNumeric
 AguaLFrontSourceSubValNumeric AguaLFrontSourceSlotNat AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix
 AguaLFrontSourceObjectMember AguaLFrontSourceMemberInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_sub_bit_definition : AguaCheckerSourceFn1591=exactSubBit.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_sub_bit_lookup : lookup AguaCheckerSourceProgram "sub_bit"=Some exactSubBit.
Proof. rewrite <-checker_sub_bit_definition;vm_compute;reflexivity. Qed.
Theorem checker_sub_val_definition : AguaCheckerSourceFn1594=
 exactSubVal "scan_binder_info" "scan_bool" "scan_nat_list" "scan_string" "slot_nat".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_sub_val_lookup : lookup AguaCheckerSourceProgram "sub_val"=
 Some(exactSubVal "scan_binder_info" "scan_bool" "scan_nat_list" "scan_string" "slot_nat").
Proof. rewrite <-checker_sub_val_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_sub_bit_natural fuel s kind key values final :
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_bit"[kind;key]s=Ok(values,final) ->
 values=[W(Z.of_nat(subBitNatural(Z.to_nat(U kind))(Z.to_nat(U key))))] /\ final=s.
Proof.
 intro Run;destruct(sub_bit_invoke AguaCheckerSourceProgram fuel "sub_bit" s kind key values final
 checker_sub_bit_lookup Run)as[Values Same];rewrite sub_bit_value in Values;auto.
Qed.
Theorem checker_sub_val_numeric_source fuel s position key value values final :
 ordinarySubKey key=true -> Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"sub_val"[position;key;value]s=Ok(values,final) ->
 values=[W(Z.of_nat(numberSlot(frontInput(heap s))(Z.to_nat(U position))(Z.to_nat(U value))))] /\ final=s.
Proof.
 apply(sub_val_numeric_source AguaCheckerSourceProgram fuel "sub_val" "scan_binder_info" "scan_bool"
 "scan_nat_list" "scan_string" "slot_nat" "num_end" "skip_digits");
 [exact checker_sub_val_lookup|exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup].
Qed.
Theorem checker_next_member_object {State}(fields:Key->option(Slot State))required seen(state:State)
 fuel s index want values final :
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"next_member"[index;W(Z.of_nat(wantCode want))]s=Ok(values,final) ->
 exists view,values=encodeMember(viewWords view) /\
 successOnly(scanLoop fields required(frontInput(heap s))(Z.to_nat(U index))want seen state)=
 finishComplete fields required(frontInput(heap s))seen state view /\ final=s.
Proof.
 apply(@next_member_object State fields required seen state AguaCheckerSourceProgram fuel "next_member"
 "key_end" "value_at" "skip_ws" "key_at");
 [exact checker_next_member_lookup|exact checker_key_end_lookup|exact checker_value_at_lookup|
 exact checker_skip_ws_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready].
Qed.
Print Assumptions checker_sub_bit_natural.
Print Assumptions checker_sub_val_numeric_source.
Print Assumptions checker_next_member_object.
'''

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
    a.output.mkdir(parents=True,exist_ok=True)
    (a.output/'AguaCheckerFrontObjectPrefix.v').write_text(TEXT)
    print('Generated exact sub_bit/sub_val comparisons and actual member-to-object prefix bridge.')
if __name__=='__main__':main()
