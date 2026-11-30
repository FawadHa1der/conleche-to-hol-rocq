#!/usr/bin/env python3
"""Bind each actual constructor-object list append to allocation, full typed metadata and two-arena prefix lifetime."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted AguaLFrontInputList
 ScanTypes ScanCursorResult ScanCursorIndCtor AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode
 AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectListAppend AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorStored AguaLFrontInductiveRecListEnvironment
 AguaCheckerSourceProgram AguaCheckerFrontInductiveFieldAlloc AguaCheckerFrontInductiveCtorInitializedLimits.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted AguaLFrontInputList
 ScanTypes ScanCursorResult AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode
 AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectListAppend AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorStored AguaLFrontInductiveRecListEnvironment.
From ConLeche Require Import AguaLFrontInductiveCtorLimits.
Import AguaLFrontInductiveCtorLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_ctor_append_limits fuel s final start record ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)70->WorkReady(heap s)71->
 locals s 1=W 1->locals s 8=W 10->locals s 2=W(Z.of_nat start)->
 ScanCursorIndCtor.scanIndCtor(frontInput(heap s))start=Success record ending->
 IndObjectListAppended AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)s final->
 RecListPreserved(heap s)(heap final)/\
 U(readWord(heap final)(tier0 70)(W 0))=U(readWord(heap s)(tier0 70)(W 0))+10/\
 U(locals final 7)=U(readWord(heap s)(tier0 70)(W 0))+1/\
 RecordOwned(heap final)(locals final 7)(W 10)/\CtorStored(heap final)(locals final 7)record/\CtorLimits record/\locals final 2=W(Z.of_nat ending).
Proof.
 intros Size Ready Lists Kind Width Cursor Parsed
 [allocatedValues[allocated[values[after[Allocate[Object[Progress Final]]]]]]].
 rewrite Kind,Width in Allocate;rewrite Kind,Cursor in Object.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Allocate)|].
 destruct(checker_inductive_field_allocate fuel s(W 1)(W 10)allocatedValues allocated Ready Allocate)
 as(AllocatedLocals & base & Values & Fresh & Header & AllocatedReady & Block & AllocatedFrame & Prefix).
 change(indFieldAllocArray(W 1))with 70%nat in *;change(U(W 10))with 10 in Header.
 subst allocatedValues;cbn[hd]in Object,Final.
 assert(Other:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 assert(AllocatedLists:WorkReady(heap allocated)71)by(eapply work_ready_frame;[exact AllocatedFrame|exact Other|exact Lists]).
 assert(AllocatedRead:forall index,readWord(heap allocated)(tier0 71)index=readWord(heap s)(tier0 71)index).
 { intro index;exact(work_read_frame _ _ _ 71 index AllocatedFrame Other). }
 assert(AllocatedSize:Z.of_nat(List.length(AguaL.bytes(heap allocated)243))<wordModulus).
 { rewrite(word_store_bytes _ _ _ AllocatedFrame);exact Size. }
 assert(AllocatedParsed:ScanCursorIndCtor.scanIndCtor(frontInput(heap allocated))start=Success record ending).
 { unfold frontInput;rewrite(word_store_bytes _ _ _ AllocatedFrame);exact Parsed. }
 destruct(checker_inductive_ctor_initialized_limits(Datatypes.S fuel)(State(heap allocated)(locals s))start base values after record ending
 AllocatedSize(conj AllocatedReady Block)AllocatedParsed Object)as[Returned[Locals[Stored[Limits Preserved]]]].
 destruct Preserved as[AfterOwned AfterHeader AfterFrame Outside].
 cbn[heap]in AfterHeader,AfterFrame,Outside.
 assert(AfterLists:WorkReady(heap after)71)by(eapply work_ready_frame;[exact AfterFrame|exact Other|exact AllocatedLists]).
 assert(AfterRead:forall index,readWord(heap after)(tier0 71)index=readWord(heap allocated)(tier0 71)index).
 { intro index;exact(work_read_frame _ _ _ 71 index AfterFrame Other). }
 subst final;cbn[heap locals setLoc Nat.eqb];rewrite Returned;cbn[hd].
 split.
 - constructor;[exact(proj1 AfterOwned)|exact AfterLists| | | | |].
   + rewrite AfterHeader,Header;lia.
   + rewrite AfterRead,AllocatedRead;lia.
   + intros index Bound;rewrite Outside;[apply Prefix;exact Bound|left;lia].
   + intros index Bound;rewrite AfterRead;apply AllocatedRead.
   + apply word_store_widen with(allowed:=[70]%nat);[cbn;intuition|].
     eapply word_store_trans;[exact AllocatedFrame|exact AfterFrame].
 - split;[rewrite AfterHeader;exact Header|split;[exact Fresh|split;[exact AfterOwned|split;[exact Stored|split;[exact Limits|reflexivity]]]]].
Qed.
Print Assumptions checker_inductive_ctor_append_limits.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveCtorAppendLimits.v').write_text(TEXT)
    print('Generated actual constructor-object append with exact ordered metadata and both arena lifetimes.')

if __name__=='__main__':main()
