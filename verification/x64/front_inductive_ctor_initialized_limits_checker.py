#!/usr/bin/env python3
"""Compose the actual zero presence-flag writes with complete constructor object hydration."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanTypes ScanCursorResult ScanCursorIndCtor AguaLFrontInductiveRecordOwnership AguaLFrontInductiveObjectListFlags
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorFlags AguaCheckerSourceProgram AguaCheckerFrontInductiveCtorObjectLimits.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList ScanTypes ScanCursorResult
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveObjectListFlags AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorFlags.
From ConLeche Require Import AguaLFrontInductiveCtorLimits.
Import AguaLFrontInductiveCtorLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_ctor_initialized_limits fuel s start base returned final record ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 10)->
 ScanCursorIndCtor.scanIndCtor(frontInput(heap s))start=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[W(Z.of_nat start);W 1;base]
 (State(indObjectFlagsMemory(heap s)(W 1)base)(locals s))=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\CtorStored(heap final)base record/\CtorLimits record/\RecordPreserved(heap s)(heap final)base(W 10).
Proof.
 intros Size Owned Parsed Run.
 destruct(ctor_flags_initial(heap s)base Owned)as[Preserved[First[Second Seen]]].
 pose proof(record_preserved_frame _ _ _ _ Preserved)as Frame.
 assert(Bytes:AguaL.bytes(indObjectFlagsMemory(heap s)(W 1)base)243=AguaL.bytes(heap s)243)
 by(exact(word_store_bytes _ _ _ Frame 243%nat)).
 assert(FlagSize:Z.of_nat(List.length(AguaL.bytes(indObjectFlagsMemory(heap s)(W 1)base)243))<wordModulus)
 by(rewrite Bytes;exact Size).
 assert(FlagParsed:ScanCursorIndCtor.scanIndCtor(frontInput(indObjectFlagsMemory(heap s)(W 1)base))start=Success record ending)
 by(unfold frontInput;rewrite Bytes;exact Parsed).
 destruct(checker_inductive_ctor_object_limits fuel(State(indObjectFlagsMemory(heap s)(W 1)base)(locals s))start base returned final record ending
 FlagSize(record_preserved_owned _ _ _ _ Preserved)First Second FlagParsed Run)as[Returned[Locals[Stored[Limits Last]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Stored|split;[exact Limits|]]]].
 eapply record_preserved_trans;[exact Preserved|exact Last].
Qed.
Print Assumptions checker_inductive_ctor_initialized_limits.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveCtorInitializedLimits.v').write_text(TEXT)
    print('Generated original constructor initializer writes followed by complete source metadata hydration.')

if __name__=='__main__':main()
