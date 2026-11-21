#!/usr/bin/env python3
"""Bind original ignored block fields to exact source values and unchanged heap."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorNatList
 AguaLFrontInductiveMemberBool AguaLFrontInductiveMemberNListPointer AguaLFrontInductiveMemberLeaf AguaLFrontInductiveSlotCode
 AguaLFrontInductiveBoolCode AguaLFrontInductiveBoolSource AguaLFrontInductiveNListPointer AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockSeenUpdate
 AguaCheckerSourceProgram AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot AguaCheckerFrontInductiveBool AguaCheckerFrontLiterals
 AguaCheckerFrontInductiveFieldPut AguaCheckerFrontInductiveNList AguaCheckerFrontSubValues AguaCheckerFrontDecimalLeaves.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult
 AguaLFrontInductiveMemberBool AguaLFrontInductiveMemberNListPointer AguaLFrontInductiveMemberLeaf AguaLFrontInductiveSlotCode
 AguaLFrontInductiveBoolCode AguaLFrontInductiveBoolSource AguaLFrontInductiveNListPointer AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockSeenUpdate.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_block_all_slot:
 indSlotValues(W 4)(W(Z.of_nat(keyCode kAll)))=[indLeafCode(indPointerLeaf false);W 0;W 0].
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_block_unsafe_slot:
 indSlotValues(W 4)(W(Z.of_nat(keyCode kIsUnsafe)))=[indLeafCode IndLeafDropBool;W 0;W 0].
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_all_ignored fuel s base position start values ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorNatList.scanNatList(frontInput(heap s))start=Success values ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kAll));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\heap final=heap s.
Proof.
 intros Size Bound Parsed Run.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(Source:ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat start))))=Success values ending).
 { rewrite U_W,Z.mod_small by lia;rewrite Nat2Z.id;exact Parsed. }
 destruct(ind_member_nlist_pointer AguaCheckerSourceProgram fuel "ind_member" s(W 4)base position(W(Z.of_nat(keyCode kAll)))
 (W(Z.of_nat start))false(W 0)(W 0)returned final values ending checker_inductive_member_lookup checker_inductive_slot_lookup
 checker_inductive_block_all_slot checker_inductive_nlist_lookup checker_nat_list_lookup checker_num_end_lookup checker_skip_digits_lookup
 checker_inductive_field_put_lookup Size Source Run)as[Returned[Locals[Heap Pointer]]].
 split;[exact Returned|split;[exact Locals|exact Heap]].
Qed.
Theorem checker_inductive_block_unsafe_ignored fuel s base position start flag ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorResult.scanBool(frontInput(heap s))start=Success flag ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kIsUnsafe));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\heap final=heap s.
Proof.
 intros Size Bound Parsed Run.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(Source:ScanCursorResult.scanBool(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat start))))=Success flag ending).
 { rewrite U_W,Z.mod_small by lia;rewrite Nat2Z.id;exact Parsed. }
 destruct(ind_member_bool_source AguaCheckerSourceProgram fuel "ind_member" s(W 4)base position(W(Z.of_nat(keyCode kIsUnsafe)))
 (W(Z.of_nat start))IndLeafDropBool(W 0)(W 0)returned final flag ending(or_intror eq_refl)
 checker_inductive_member_lookup checker_inductive_slot_lookup checker_inductive_block_unsafe_slot checker_inductive_bool_lookup
 checker_scan_bool_lookup checker_match_lit_lookup checker_inductive_field_put_lookup Size Source Run)as[Returned[Locals Heap]].
 split;[exact Returned|split;[exact Locals|exact Heap]].
Qed.
Theorem checker_inductive_block_ignored_seen m base seen record index:
 (index=0\/index=2)%nat->BlockSeen m base seen record->BlockSeen m base(Nat.lor seen(2^index))record.
Proof.
 intros Index Seen;destruct record as[[cs rs]ts];destruct Index as[->| ->].
 - apply(block_seen_update m m base seen(cs,rs,ts)(cs,rs,ts)0);try lia;try exact Seen;try exact I;intros;assumption.
 - apply(block_seen_update m m base seen(cs,rs,ts)(cs,rs,ts)2);try lia;try exact Seen;try exact I;intros;assumption.
Qed.
Print Assumptions checker_inductive_block_all_ignored.
Print Assumptions checker_inductive_block_unsafe_ignored.
Print Assumptions checker_inductive_block_ignored_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveBlockIgnored.v').write_text(TEXT)
    print('Generated original ignored block all/unsafe fields with exact parsed endpoints and unchanged heap.')

if __name__=='__main__':main()
