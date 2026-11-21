#!/usr/bin/env python3
"""Bind all actual constructor fields, including both optional flag/value pairs, to complete typed source-state updates."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes Scan ScanCursorResult ScanCursorObjectReaders ScanCursorNatList
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveCtorStored
 AguaLFrontInductiveCtorNatural AguaLFrontInductiveCtorOptional AguaLFrontInductiveCtorBoolean AguaLFrontInductiveCtorListPointer
 AguaLFrontInductiveCtorSeenNatural AguaLFrontInductiveCtorSeenOptional AguaLFrontInductiveCtorSimpleSlots AguaLFrontInductiveCtorSeenSimple
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRuleOwnership AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot
 AguaCheckerFrontInductiveBool AguaCheckerFrontLiterals AguaCheckerFrontInductiveFieldPut AguaCheckerFrontInductiveNList
 AguaCheckerFrontSubValues AguaCheckerFrontDecimalLeaves.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveCtorStored
 AguaLFrontInductiveCtorNatural AguaLFrontInductiveCtorOptional AguaLFrontInductiveCtorBoolean AguaLFrontInductiveCtorListPointer
 AguaLFrontInductiveCtorSeenNatural AguaLFrontInductiveCtorSeenOptional AguaLFrontInductiveCtorSimpleSlots AguaLFrontInductiveCtorSeenSimple.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_ctor_natural_seen fuel s base position key start index seen record value ending returned final:
 RecordOwned(heap s)base(W 10)->CtorSeen(heap s)base seen record->ctorNaturalIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))start=Success value ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 1;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 10)/\
 CtorSeen(heap final)base(Nat.lor seen(2^index))(ctorNaturalSet record index value).
Proof.
 intros Owned Seen Key Size Bounds Parsed Run.
 destruct(ind_ctor_natural_source AguaCheckerSourceProgram fuel s base position key start index value ending returned final
 checker_inductive_rule_lookups Owned Key Size Bounds Parsed Run)as[Returned[Locals[Range[Preserved[Read Other]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 eapply ctor_seen_natural;[exact(proj1(ctor_natural_dispatch key index Key))|exact Seen|exact Range|exact Preserved|exact Read|exact Other].
Qed.
Theorem checker_inductive_ctor_optional_seen fuel s base position key start index seen record value ending returned final:
 RecordOwned(heap s)base(W 10)->CtorSeen(heap s)base seen record->ctorOptionalIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))start=Success value ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 1;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 10)/\
 CtorSeen(heap final)base(Nat.lor seen(2^index))(ctorOptionalSet record index value).
Proof.
 intros Owned Seen Key Size Bounds Parsed Run.
 destruct(ind_ctor_optional_source AguaCheckerSourceProgram fuel s base position key start index value ending returned final
 checker_inductive_rule_lookups Owned Key Size Bounds Parsed Run)as[Returned[Locals[Range[Preserved[Flag[Read Other]]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 eapply ctor_seen_optional;[exact(proj1(ctor_optional_dispatch key index Key))|exact Seen|exact Range|exact Preserved|exact Flag|exact Read|exact Other].
Qed.
Theorem checker_inductive_ctor_boolean_seen fuel s base position start seen record flag ending returned final:
 RecordOwned(heap s)base(W 10)->CtorSeen(heap s)base seen record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorResult.scanBool(frontInput(heap s))start=Success flag ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 1;base;position;W(Z.of_nat(keyCode kIsUnsafe));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 10)/\
 CtorSeen(heap final)base(Nat.lor seen 4)(Scan.set_ctorIsUnsafe flag record).
Proof.
 intros Owned Seen Size Bound Parsed Run.
 destruct(ind_ctor_boolean_source AguaCheckerSourceProgram fuel s base position kIsUnsafe start 2 flag ending returned final
 checker_inductive_member_lookup checker_inductive_slot_lookup checker_inductive_bool_lookup checker_scan_bool_lookup
 checker_match_lit_lookup checker_inductive_field_put_lookup Owned eq_refl Size Bound Parsed Run)
 as[Returned[Locals[Preserved[Read Other]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 eapply ctor_seen_boolean;[exact Seen|exact Preserved|exact Read|exact Other].
Qed.
Theorem checker_inductive_ctor_parameters_seen fuel s base position start seen record values ending returned final:
 RecordOwned(heap s)base(W 10)->CtorSeen(heap s)base seen record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorNatList.scanNatList(frontInput(heap s))start=Success values ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 1;base;position;W(Z.of_nat(keyCode kLevelParams));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 10)/\
 CtorSeen(heap final)base(Nat.lor seen 8)(ctorParametersSet record values).
Proof.
 intros Owned Seen Size Bound Parsed Run.
 destruct(ind_ctor_pointer_source AguaCheckerSourceProgram fuel s base position start values ending returned final
 checker_inductive_member_lookup checker_inductive_slot_lookup checker_inductive_nlist_lookup checker_nat_list_lookup
 checker_num_end_lookup checker_skip_digits_lookup checker_inductive_field_put_lookup Owned Size Bound Parsed Run)
 as[Returned[Locals[Preserved[Pointer[Read Other]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 eapply ctor_seen_parameters;[exact Seen|exact Preserved|exact Read|exact Pointer|exact Other].
Qed.
Print Assumptions checker_inductive_ctor_natural_seen.
Print Assumptions checker_inductive_ctor_optional_seen.
Print Assumptions checker_inductive_ctor_boolean_seen.
Print Assumptions checker_inductive_ctor_parameters_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveCtorFields.v').write_text(TEXT)
    print('Generated original constructor natural, optional, Boolean and parameter full metadata updates.')

if __name__=='__main__':main()
