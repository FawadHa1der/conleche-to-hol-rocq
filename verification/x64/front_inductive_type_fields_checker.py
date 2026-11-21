#!/usr/bin/env python3
"""Bind all type-object scalar, Boolean and pointer fields to their complete typed seen-state updates."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult ScanCursorObjectReaders ScanCursorNatList
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeSourceSlots AguaLFrontInductiveTypeStored
 AguaLFrontInductiveTypeNatural AguaLFrontInductiveTypeBoolean AguaLFrontInductiveTypeListPointer
 AguaLFrontInductiveTypeSeenNatural AguaLFrontInductiveTypeSeenBoolean AguaLFrontInductiveTypePointerValues AguaLFrontInductiveTypeSeenPointer
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRuleOwnership AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot
 AguaCheckerFrontInductiveBool AguaCheckerFrontLiterals AguaCheckerFrontInductiveFieldPut AguaCheckerFrontInductiveNList
 AguaCheckerFrontSubValues AguaCheckerFrontDecimalLeaves.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeSourceSlots AguaLFrontInductiveTypeStored
 AguaLFrontInductiveTypeNatural AguaLFrontInductiveTypeBoolean AguaLFrontInductiveTypeListPointer
 AguaLFrontInductiveTypeSeenNatural AguaLFrontInductiveTypeSeenBoolean AguaLFrontInductiveTypePointerValues AguaLFrontInductiveTypeSeenPointer.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_type_natural_seen fuel s base position key start index seen record value ending returned final:
 RecordOwned(heap s)base(W 11)->TypeSeen(heap s)base seen record->typeNaturalIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))start=Success value ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 0;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 11)/\
 TypeSeen(heap final)base(Nat.lor seen(2^index))(typeNaturalSet record index value).
Proof.
 intros Owned Seen Key Size Bounds Parsed Run.
 destruct(ind_type_natural_source AguaCheckerSourceProgram fuel s base position key start index value ending returned final
 checker_inductive_rule_lookups Owned Key Size Bounds Parsed Run)as[Returned[Locals[Range[Preserved[Read Other]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 eapply type_seen_natural;[exact(proj1(type_natural_dispatch key index Key))|exact Seen|exact Range|exact Preserved|exact Read|exact Other].
Qed.
Theorem checker_inductive_type_boolean_seen fuel s base position key start index seen record flag ending returned final:
 RecordOwned(heap s)base(W 11)->TypeSeen(heap s)base seen record->typeBooleanIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorResult.scanBool(frontInput(heap s))start=Success flag ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 0;base;position;W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 11)/\
 TypeSeen(heap final)base(Nat.lor seen(2^index))(typeBooleanSet record index flag).
Proof.
 intros Owned Seen Key Size Bound Parsed Run.
 destruct(ind_type_boolean_source AguaCheckerSourceProgram fuel s base position key start index flag ending returned final
 checker_inductive_member_lookup checker_inductive_slot_lookup checker_inductive_bool_lookup checker_scan_bool_lookup
 checker_match_lit_lookup checker_inductive_field_put_lookup Owned Key Size Bound Parsed Run)
 as[Returned[Locals[Preserved[Read Other]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 eapply type_seen_boolean;[exact(proj1(type_boolean_dispatch key index Key))|exact Seen|exact Preserved|exact Read|exact Other].
Qed.
Theorem checker_inductive_type_pointer_seen fuel s base position start keep seen record values ending returned final:
 RecordOwned(heap s)base(W 11)->TypeSeen(heap s)base seen record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorNatList.scanNatList(frontInput(heap s))start=Success values ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 0;base;position;W(Z.of_nat(keyCode(typePointerKey keep)));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 11)/\
 TypeSeen(heap final)base(Nat.lor seen(if keep then 32 else 1))(if keep then typeParametersSet record values else record).
Proof.
 intros Owned Seen Size Bound Parsed Run.
 destruct(ind_type_pointer_source AguaCheckerSourceProgram fuel s base position start keep values ending returned final
 checker_inductive_member_lookup checker_inductive_slot_lookup checker_inductive_nlist_lookup checker_nat_list_lookup
 checker_num_end_lookup checker_skip_digits_lookup checker_inductive_field_put_lookup Owned Size Bound Parsed Run)
 as[Returned[Locals[Preserved[Pointer[Read Other]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]];destruct keep.
 - eapply type_seen_parameters;[exact Seen|exact Preserved|exact(Read eq_refl)|exact Pointer|].
   intros other BoundOther Different;apply Other;[exact BoundOther|right;exact Different].
 - apply type_seen_ignored;eapply type_seen_preserved;[exact Seen|exact Preserved|].
   intros offset Offset;apply Other;[exact Offset|left;reflexivity].
Qed.
Print Assumptions checker_inductive_type_natural_seen.
Print Assumptions checker_inductive_type_boolean_seen.
Print Assumptions checker_inductive_type_pointer_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveTypeFields.v').write_text(TEXT)
    print('Generated original type-object scalar, Boolean, parameter and ignored-field full metadata updates.')

if __name__=='__main__':main()
