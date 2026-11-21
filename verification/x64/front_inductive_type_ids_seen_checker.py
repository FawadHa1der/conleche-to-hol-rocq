#!/usr/bin/env python3
"""Connect actual type constructor-ID field publication to the full typed seen-state invariant."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes Scan ScanCursorResult ScanCursorNatList
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecEnvironment
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeSeenIds AguaCheckerSourceProgram AguaCheckerFrontInductiveTypeIds.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecEnvironment
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeSeenIds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_type_ids_seen fuel s base position start seen record values ending returned final:
 RecordOwned(heap s)base(W 11)->WorkReady(heap s)71->TypeSeen(heap s)base seen record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorNatList.scanNatList(frontInput(heap s))start=Success values ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 0;base;position;W(Z.of_nat(keyCode kCtors));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecPreserved(heap s)(heap final)base/\
 TypeSeen(heap final)base(Nat.lor seen 2)(Scan.set_typeCtors values record).
Proof.
 intros Owned Lists Seen Size Bound Parsed Run.
 destruct(checker_inductive_type_ids_hydration fuel s base position start returned final values ending Owned Lists Size Bound Parsed Run)
 as[Returned[Locals[Preserved[vector[Vector[Pointer[Count Other]]]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 eapply type_seen_ids;[exact Seen|exact(rec_preserved_frame _ _ _ Preserved)|exact Pointer|exact Count|exact Vector|exact Other].
Qed.
Print Assumptions checker_inductive_type_ids_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveTypeIdsSeen.v').write_text(TEXT)
    print('Generated original type constructor-ID field with full source seen-state preservation.')

if __name__=='__main__':main()
