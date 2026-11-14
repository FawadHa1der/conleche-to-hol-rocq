#!/usr/bin/env python3
"""Verify exact next_member and its full successful finite-input execution."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''(** Exact pinned next_member, its real helper callees, and all loop branches. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontMemberCode AguaLFrontMemberTotal AguaLFrontMemberResult
 AguaLFrontInputList AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberResult
 AguaCheckerFrontDecimalLeaves AguaCheckerFrontKeyEnd AguaCheckerFrontValueAt AguaCheckerFrontKeyAt
 AguaCheckerSourcePart037 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontMemberCode AguaLFrontMemberTotal AguaLFrontMemberResult.
Import AguaLFrontInputList AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_next_member_definition :
 AguaCheckerSourceFn1204=exactNextMember "key_end" "value_at" "key_at".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_next_member_lookup : lookup AguaCheckerSourceProgram "next_member"=
 Some(exactNextMember "key_end" "value_at" "key_at").
Proof. rewrite <-checker_next_member_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_next_member_result fuel s index want values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"next_member"[index;want]s=Ok(values,final) ->
 values=nextMemberValue(heap s)index want /\ final=s.
Proof.
 apply(next_member_result AguaCheckerSourceProgram fuel "next_member" "key_end" "value_at" "skip_ws" "key_at");
 [exact checker_next_member_lookup|exact checker_key_end_lookup|exact checker_value_at_lookup|
 exact checker_skip_ws_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready].
Qed.
Print Assumptions checker_next_member_definition.
Print Assumptions checker_next_member_result.
Theorem checker_next_member_source fuel s index want values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"next_member"[index;want]s=Ok(values,final) ->
 values=encodeMember(sourceMemberValue(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U want))) /\ final=s.
Proof.
 apply(next_member_source AguaCheckerSourceProgram fuel "next_member" "key_end" "value_at" "skip_ws" "key_at");
 [exact checker_next_member_lookup|exact checker_key_end_lookup|exact checker_value_at_lookup|
 exact checker_skip_ws_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready].
Qed.
Print Assumptions checker_next_member_source.
'''


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    a = p.parse_args()
    source = ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    a.output.mkdir(parents=True, exist_ok=True)
    (a.output/'AguaCheckerFrontMember.v').write_text(TEXT)
    print('Generated exact next_member function and full fuel-independent result contract.')


if __name__ == '__main__':
    main()
