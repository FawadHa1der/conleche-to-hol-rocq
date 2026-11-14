#!/usr/bin/env python3
"""Specialize constructed full member execution and exact source result."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Complete pinned next_member execution, not conditional on an already
    successful call. The exact finite source member result is returned. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontKeyFrontComplete AguaLFrontMemberTotal AguaLFrontMemberInvocationComplete
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop
 AguaCheckerFrontMember AguaCheckerFrontDecimalLeaves AguaCheckerFrontKeyEnd
 AguaCheckerFrontValueAt AguaCheckerFrontKeyAt AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontKeyFrontComplete AguaLFrontMemberTotal AguaLFrontMemberInvocationComplete
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_key_at_complete fuel s index count:
 U index+1<Z.of_nat(List.length(bytes(heap s)243)) ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"key_at"[index;count]s=
 Ok([keyAtValue frontKeyGroups(heap s)index count],s).
Proof. apply front_key_at_complete;[exact checker_key_at_lookup|exact checker_key_groups_ready]. Qed.
Theorem checker_next_member_complete fuel s index want:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)-Z.to_nat(U index)+2<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"next_member"[index;want]s=
 Ok(nextMemberValue(heap s)index want,s).
Proof.
 apply(next_member_complete AguaCheckerSourceProgram fuel "next_member" "key_end" "value_at" "skip_ws" "key_at");
 [exact checker_next_member_lookup|exact checker_key_end_lookup|exact checker_value_at_lookup|
 exact checker_skip_ws_lookup|exact checker_key_at_lookup|exact checker_key_groups_ready].
Qed.
Theorem checker_next_member_source_complete fuel s index want:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)-Z.to_nat(U index)+2<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"next_member"[index;want]s=
 Ok(encodeMember(sourceMemberValue(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U want))),s).
Proof.
 intros Size Enough;pose proof(checker_next_member_complete fuel s index want Size Enough)as Run.
 destruct(checker_next_member_source fuel s index want(nextMemberValue(heap s)index want)s Size Run)as[Values State].
 rewrite <-Values;exact Run.
Qed.
Theorem checker_next_member_source_finite s index want:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(3+List.length(bytes(heap s)243))%nat)
 "next_member"[index;want]s=
 Ok(encodeMember(sourceMemberValue(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U want))),s).
Proof.
 intro Size;pose proof(next_member_finite AguaCheckerSourceProgram "next_member" "key_end" "value_at" "skip_ws" "key_at"
 s index want checker_next_member_lookup checker_key_end_lookup checker_value_at_lookup checker_skip_ws_lookup
 checker_key_at_lookup checker_key_groups_ready Size)as Run.
 destruct(checker_next_member_source _ s index want(nextMemberValue(heap s)index want)s Size Run)as[Values State].
 rewrite <-Values;exact Run.
Qed.
Print Assumptions checker_next_member_source_finite.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontMemberCompletion.v').write_text(TEXT)
    print('Generated complete actual next_member execution and source result.')


if __name__ == '__main__':
    main()
