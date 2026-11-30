#!/usr/bin/env python3
"""Bind complete original block object histories to typed metadata and both arena-preservation invariants."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLWordStoreFrame AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontSourceMemberBounds AguaLFrontSourceNatListWords
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveBlockStored AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedRecord AguaLFrontInductiveBlockSourceStep
 AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectTrace AguaCheckerSourceProgram AguaCheckerFrontInductiveBlockMemberSeen AguaCheckerFrontInductiveBlockMemberAllLimits AguaLFrontInductiveBlockAllLimits.
Import ListNotations X64Words AguaL AguaLWordStoreFrame AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontSourceMemberBounds AguaLFrontSourceNatListWords
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveBlockStored AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedRecord AguaLFrontInductiveBlockSourceStep
 AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectTrace AguaLFrontInductiveBlockAllLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_trace_all_limits s want count signal final:
 IndObjectTrace AguaCheckerSourceProgram s want count signal final->forall base seen record result ending,
 locals s 1=W 4->locals s 2=base->RecordOwned(heap s)base(W 6)->WorkReady(heap s)71->BlockSeen(heap s)base seen record->BlockAllLimits record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 blockLoop(frontInput(heap s))(Z.to_nat(U(locals s 0)))want seen record=Some(result,ending)->
 signal=Returned[W(Z.of_nat ending)]/\BlockStored(heap final)base result/\BlockAllLimits result/\NestedPreserved(heap s)(heap final)base(W 6).
Proof.
 intro Trace;induction Trace as[s want position trailing signal final View Returned Heap|
 s want position key start middle count signal final fuel View Result Frame Trace IH];
 intros base seen record result ending Kind Base Owned Lists Seen Limits Size Parsed.
 - destruct(block_source_close _ _ _ _ _ _ _ _ _ View Parsed)as[Complete[Record Ending]].
   subst result ending;split;[rewrite Returned,natural_increment;reflexivity|split].
   + rewrite Heap;exact(block_seen_required _ _ _ _ Seen Complete).
   + split;[exact Limits|rewrite Heap;apply nested_preserved_refl;assumption].
 - destruct(block_source_field _ _ _ _ _ _ _ _ _ _ View Parsed)
   as[slot[next[endpoint[Field[Fresh[Read[Progress Rest]]]]]]].
   destruct Result as[Normal[values[after[Call[CallProgress Middle]]]]].
   rewrite Kind,Base in Call;destruct(member_field_bounds _ _ _ _ _ _ View)as[_ Bounds].
   destruct(checker_inductive_block_member_seen fuel s base position key start seen record slot next endpoint values after
   Owned Seen Lists Size Bounds Field Read Call)as[Values[Locals[Preserved NextSeen]]].
   pose proof(checker_inductive_block_member_all_limits fuel s base position key start record slot next endpoint values after
   (proj1 Owned)Lists Limits Size Field Read Call)as NextLimits.
   destruct(ind_object_field_registers s(heap after)values position key start)
   as[MiddleHeap[MiddleCursor[MiddleKind[MiddleBase MiddleWant]]]].
   assert(HeapMiddle:heap middle=heap after)by(rewrite Middle;exact MiddleHeap).
   assert(KindMiddle:locals middle 1=W 4)by(rewrite Middle,MiddleKind;exact Kind).
   assert(BaseMiddle:locals middle 2=base)by(rewrite Middle,MiddleBase;exact Base).
   assert(OwnedMiddle:RecordOwned(heap middle)base(W 6))by(rewrite HeapMiddle;exact(nested_owned _ _ _ _ Preserved)).
   assert(ListsMiddle:WorkReady(heap middle)71)by(rewrite HeapMiddle;exact(nested_lists _ _ _ _ Preserved)).
   assert(SeenMiddle:BlockSeen(heap middle)base(Nat.lor seen(ScanCursorObject.ScanCursorObject.mask slot))next)by(rewrite HeapMiddle;exact NextSeen).
   assert(Bytes:AguaL.bytes(heap middle)243=AguaL.bytes(heap s)243)by(exact(word_store_bytes _ _ _ Frame 243%nat)).
   assert(Input:frontInput(heap middle)=frontInput(heap s))by(unfold frontInput;rewrite Bytes;reflexivity).
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus)by(rewrite Bytes;exact Size).
   assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
   pose proof(block_loop_inside _ _ _ _ _ _ _ Rest)as EndpointBound.
   assert(Cursor:Z.to_nat(U(locals middle 0))=endpoint).
   { rewrite Middle,MiddleCursor,Values;cbn[hd];rewrite U_W,Z.mod_small by lia;apply Nat2Z.id. }
   assert(NextSource:blockLoop(frontInput(heap middle))(Z.to_nat(U(locals middle 0)))false(Nat.lor seen(ScanCursorObject.ScanCursorObject.mask slot))next=Some(result,ending)).
   { rewrite Input,Cursor;exact Rest. }
   destruct(IH base(Nat.lor seen(ScanCursorObject.ScanCursorObject.mask slot))next result ending KindMiddle BaseMiddle OwnedMiddle ListsMiddle SeenMiddle NextLimits SizeMiddle NextSource)
   as[Signal[Stored[FinalLimits LastPreserved]]].
   split;[exact Signal|split;[exact Stored|split;[exact FinalLimits|]]].
   apply(nested_preserved_trans(heap s)(heap middle)(heap final)base(W 6));[rewrite HeapMiddle;exact Preserved|exact LastPreserved].
Qed.
Print Assumptions checker_inductive_block_trace_all_limits.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveBlockTraceAllLimits.v').write_text(TEXT)
    print('Generated complete original block object history to strict source metadata and compositional arena preservation.')

if __name__=='__main__':main()
