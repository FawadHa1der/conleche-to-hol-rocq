#!/usr/bin/env python3
"""Bind every accepted strict source type-object field to original member execution and complete metadata preservation."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle Scan ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorNatList ScanCursorIndType
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeSourceSlots AguaLFrontInductiveTypeStored
 AguaLFrontInductiveTypeListPointer AguaLFrontInductiveTypePointerValues AguaLFrontInductiveTypeSourceStep AguaLFrontInductiveRecEnvironment
 AguaCheckerSourceProgram AguaCheckerFrontInductiveTypeFields AguaCheckerFrontInductiveTypeIdsSeen.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult ScanCursorObject
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeSourceSlots AguaLFrontInductiveTypeStored
 AguaLFrontInductiveTypeListPointer AguaLFrontInductiveTypePointerValues AguaLFrontInductiveTypeSourceStep AguaLFrontInductiveRecEnvironment.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_type_member_seen fuel s base position key start seen record slot next ending returned final:
 RecordOwned(heap s)base(W 11)->WorkReady(heap s)71->TypeSeen(heap s)base seen record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorIndType.fields key=Some slot->read slot(frontInput(heap s))start record=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 0;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecPreserved(heap s)(heap final)base/\TypeSeen(heap final)base(Nat.lor seen(mask slot))next.
Proof.
 intros Owned Lists Seen Size Bounds Field Parsed Run.
 destruct(type_source_key_cases key slot Field)as[[index Natural]|[[index Boolean]|[Key|[Key|Key]]]].
 - rewrite(type_natural_source_slot key index Natural)in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorObjectReaders.natural(frontInput(heap s))start)as[value endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   destruct(checker_inductive_type_natural_seen fuel s base position key start index seen record value endpoint returned final
   Owned Seen Natural Size Bounds Source Run)as[Returned[Locals[Preserved Next]]].
   split;[exact Returned|split;[exact Locals|split;[apply rec_preserved_record;assumption|exact Next]]].
 - rewrite(type_boolean_source_slot key index Boolean)in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorResult.scanBool(frontInput(heap s))start)as[flag endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   destruct(checker_inductive_type_boolean_seen fuel s base(W(Z.of_nat position))key start index seen record flag endpoint returned final
   Owned Seen Boolean Size(proj2 Bounds)Source Run)as[Returned[Locals[Preserved Next]]].
   split;[exact Returned|split;[exact Locals|split;[apply rec_preserved_record;assumption|exact Next]]].
 - subst key;cbn[ScanCursorIndType.fields]in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   destruct(checker_inductive_type_pointer_seen fuel s base(W(Z.of_nat position))start true seen record values endpoint returned final
   Owned Seen Size(proj2 Bounds)Source Run)as[Returned[Locals[Preserved Next]]].
   split;[exact Returned|split;[exact Locals|split;[apply rec_preserved_record;assumption|exact Next]]].
 - subst key;cbn[ScanCursorIndType.fields]in Field;injection Field as <-.
   cbn[ScanCursorObjectReaders.slotDrop read slotOf]in Parsed;destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   destruct(checker_inductive_type_pointer_seen fuel s base(W(Z.of_nat position))start false seen record values endpoint returned final
   Owned Seen Size(proj2 Bounds)Source Run)as[Returned[Locals[Preserved Next]]].
   split;[exact Returned|split;[exact Locals|split;[apply rec_preserved_record;assumption|exact Next]]].
 - subst key;cbn[ScanCursorIndType.fields]in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   exact(checker_inductive_type_ids_seen fuel s base(W(Z.of_nat position))start seen record values endpoint returned final Owned Lists Seen Size(proj2 Bounds)Source Run).
Qed.
Print Assumptions checker_inductive_type_member_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveTypeMemberSeen.v').write_text(TEXT)
    print('Generated exhaustive original type-object member refinement to strict source field slots and full metadata.')

if __name__=='__main__':main()
