#!/usr/bin/env python3
"""Bind every accepted strict source constructor field to original member execution and complete metadata preservation."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle Scan ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorNatList ScanCursorIndCtor
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveCtorStored
 AguaLFrontInductiveCtorSimpleSlots AguaLFrontInductiveCtorSourceStep AguaCheckerSourceProgram AguaCheckerFrontInductiveCtorFields.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult ScanCursorObject
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorSourceSlots AguaLFrontInductiveCtorStored
 AguaLFrontInductiveCtorSimpleSlots AguaLFrontInductiveCtorSourceStep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_ctor_member_seen fuel s base position key start seen record slot next ending returned final:
 RecordOwned(heap s)base(W 10)->CtorSeen(heap s)base seen record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorIndCtor.fields key=Some slot->read slot(frontInput(heap s))start record=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 1;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 10)/\CtorSeen(heap final)base(Nat.lor seen(mask slot))next.
Proof.
 intros Owned Seen Size Bounds Field Parsed Run.
 destruct(ctor_source_key_cases key slot Field)as[[index Natural]|[[index Optional]|[Key|Key]]].
 - rewrite(ctor_natural_source_slot key index Natural)in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorObjectReaders.natural(frontInput(heap s))start)as[value endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   exact(checker_inductive_ctor_natural_seen fuel s base position key start index seen record value endpoint returned final Owned Seen Natural Size Bounds Source Run).
 - rewrite(ctor_optional_source_slot key index Optional)in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorObjectReaders.natural(frontInput(heap s))start)as[value endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   exact(checker_inductive_ctor_optional_seen fuel s base position key start index seen record value endpoint returned final Owned Seen Optional Size Bounds Source Run).
 - subst key;rewrite ctor_boolean_source_slot in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorResult.scanBool(frontInput(heap s))start)as[flag endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   exact(checker_inductive_ctor_boolean_seen fuel s base(W(Z.of_nat position))start seen record flag endpoint returned final Owned Seen Size(proj2 Bounds)Source Run).
 - subst key;rewrite ctor_parameters_source_slot in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   exact(checker_inductive_ctor_parameters_seen fuel s base(W(Z.of_nat position))start seen record values endpoint returned final Owned Seen Size(proj2 Bounds)Source Run).
Qed.
Print Assumptions checker_inductive_ctor_member_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveCtorMemberSeen.v').write_text(TEXT)
    print('Generated exhaustive original constructor member refinement to strict source field slots and full metadata.')

if __name__=='__main__':main()
