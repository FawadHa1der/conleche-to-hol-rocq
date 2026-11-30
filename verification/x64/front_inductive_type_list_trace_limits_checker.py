#!/usr/bin/env python3
"""Bind complete actual inductive type list histories to strict ordered metadata and two-arena lifetime."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Complete actual inductive type-list histories hydrate the ordered strict source
    list, retaining earlier inductive type records across every later child execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceNatListWords
 ScanTypes ScanCursor AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListIteration AguaLFrontInductiveObjectListTrace AguaLFrontInductiveTypeStored AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveRecListEnvironment AguaLFrontInductiveTypeListEnvironment AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeListSource AguaLFrontInductiveListCursor
 AguaLFrontInductiveTypeSourceBounds AguaCheckerSourceProgram AguaCheckerFrontInductiveTypeAppendLimits AguaLFrontInductiveTypeLimits.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceNatListWords
 ScanTypes AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListIteration AguaLFrontInductiveObjectListTrace AguaLFrontInductiveTypeStored AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveRecListEnvironment AguaLFrontInductiveTypeListEnvironment AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeListSource AguaLFrontInductiveListCursor
 AguaLFrontInductiveTypeSourceBounds AguaLFrontInductiveTypeLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_type_list_trace_limits s count signal final:
 IndObjectListTrace AguaCheckerSourceProgram s count signal final->
 forall base acc want records ending,
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)70->WorkReady(heap s)71->locals s 1=W 0->locals s 8=W 11->
 U(readWord(heap s)(tier0 70)(W 0))=U base-1+11*Z.of_nat(List.length acc)->
 TypeVector(heap s)base(rev acc)->Forall TypeLimits acc->
 typeListLoop(frontInput(heap s))(Z.to_nat(U(locals s 2)))acc want=Some(records,ending)->
 exists total,signal=Returned[locals s 3;total;W(Z.of_nat ending)]/\TypeVector(heap final)base records/\Forall TypeLimits records/\
 (List.length records=List.length acc+count)%nat/\RecListPreserved(heap s)(heap final)/\
 U(readWord(heap final)(tier0 70)(W 0))=U(readWord(heap s)(tier0 70)(W 0))+11*Z.of_nat count.
Proof.
 intro Trace.
 induction Trace as[s signal final Closed|s middle count signal final Bound Keep Skipped Tail IH|
 s middle count signal final fuel Bound Keep Added Tail IH];intros base acc want records ending Size Ready Lists Kind Width Header Vector Limits Parsed.
 - destruct Closed as[Signal[Heap[Bound[b[Byte Close]]]]].
   pose proof(list_cursor_bound _ _ Size Bound)as Inside.
   pose proof(proj1(list_cursor_byte_is _ _ _ 93 Byte ltac:(lia))Close)as SourceClose.
   change(ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U(locals s 2)))=93%nat)in SourceClose.
   destruct(type_list_source_close _ _ _ _ _ _ Inside SourceClose Parsed)as[RecordsResult Ending].
   subst records ending;exists(locals s 4);split.
   + rewrite Signal;rewrite <-(list_cursor_word(locals s 2))at 1;rewrite natural_increment;reflexivity.
   + split;[rewrite Heap;exact Vector|split;[apply Forall_rev;exact Limits|split;[rewrite rev_length;lia|split]]].
     * rewrite Heap;apply rec_list_preserved_refl;assumption.
     * rewrite Heap;lia.
 - destruct Keep as[KindMiddle[BaseMiddle WidthMiddle]].
   destruct Skipped as[b[Byte[NotClose[NotObject[Heap[Counter Cursor]]]]]].
   pose proof(list_cursor_bound _ _ Size Bound)as Inside.
   assert(SourceNotClose:ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U(locals s 2)))<>93%nat).
   { intro Equal;apply NotClose;apply(proj2(list_cursor_byte_is _ _ _ 93 Byte ltac:(lia)));exact Equal. }
   assert(SourceNotObject:ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U(locals s 2)))<>123%nat).
   { intro Equal;apply NotObject;apply(proj2(list_cursor_byte_is _ _ _ 123 Byte ltac:(lia)));exact Equal. }
   destruct(type_list_source_skip _ _ _ _ _ _ Inside SourceNotClose SourceNotObject Parsed)as[nextWant Rest].
   assert(Next:typeListLoop(frontInput(heap middle))(Z.to_nat(U(locals middle 2)))acc nextWant=Some(records,ending)).
   { rewrite Heap,Cursor,(list_cursor_next(heap s)(locals s 2)Bound);exact Rest. }
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus)by(rewrite Heap;exact Size).
   assert(ReadyMiddle:WorkReady(heap middle)70)by(rewrite Heap;exact Ready).
   assert(ListsMiddle:WorkReady(heap middle)71)by(rewrite Heap;exact Lists).
   assert(HeaderMiddle:U(readWord(heap middle)(tier0 70)(W 0))=U base-1+11*Z.of_nat(List.length acc))by(rewrite Heap;exact Header).
   assert(VectorMiddle:TypeVector(heap middle)base(rev acc))by(rewrite Heap;exact Vector).
   rewrite Kind in KindMiddle;rewrite Width in WidthMiddle.
   destruct(IH base acc nextWant records ending SizeMiddle ReadyMiddle ListsMiddle KindMiddle WidthMiddle HeaderMiddle VectorMiddle Limits Next)
   as[total[Returned[Stored[FinalLimits[Count[Preserved Growth]]]]]];exists total;rewrite BaseMiddle in Returned;split;[exact Returned|split;[exact Stored|split;[exact FinalLimits|split;[exact Count|]]]].
   rewrite Heap in Preserved,Growth;split;assumption.
 - destruct Keep as[KindMiddle[BaseMiddle WidthMiddle]].
   destruct Added as[b[Byte[Object Append]]].
   pose proof(list_cursor_bound _ _ Size Bound)as Inside.
   pose proof(proj1(list_cursor_byte_is _ _ _ 123 Byte ltac:(lia))Object)as SourceObject.
   change(ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U(locals s 2)))=123%nat)in SourceObject.
   destruct(type_list_source_object _ _ _ _ _ _ Inside SourceObject Parsed)as[record[endpoint[Child[Progress Rest]]]].
   destruct(checker_inductive_type_append_limits fuel(setLoc s 5(W(UB b)))middle(Z.to_nat(U(locals s 2)))record endpoint
   Size Ready Lists Kind Width ltac:(cbn[locals setLoc Nat.eqb];symmetry;apply list_cursor_word)Child Append)
   as[Preserved[Growth[Fresh[Owned[Stored[RecordLimits Cursor]]]]]].
   cbn[setLoc heap]in Preserved,Growth,Fresh.
   pose proof(rec_list_records _ _ Preserved)as ReadyMiddle.
   pose proof(rec_list_lists _ _ Preserved)as ListsMiddle.
   pose proof(rec_list_frame _ _ Preserved)as Frame.
   assert(Address:typeAddress base(List.length(rev acc))=locals middle 7).
   { unfold typeAddress;rewrite rev_length;replace(U base+11*Z.of_nat(List.length acc))with(U(locals middle 7))by lia;apply W_U. }
   assert(VectorMiddle:TypeVector(heap middle)base(rev(record::acc))).
   { cbn[rev];apply type_vector_snoc.
     - exact(type_list_vector_retained _ _ _ _ Preserved Vector).
     - rewrite Address;exact Owned.
     - rewrite Address;exact Stored. }
   assert(HeaderMiddle:U(readWord(heap middle)(tier0 70)(W 0))=U base-1+11*Z.of_nat(List.length(record::acc))).
   { cbn[List.length];rewrite Nat2Z.inj_succ;lia. }
   assert(Input:frontInput(heap middle)=frontInput(heap s))by(unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);reflexivity).
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus).
   { rewrite(word_store_bytes _ _ _ Frame);exact Size. }
   pose proof(type_source_endpoint_bound _ _ _ _ Child)as EndBound.
   assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
   assert(Next:typeListLoop(frontInput(heap middle))(Z.to_nat(U(locals middle 2)))(record::acc)false=Some(records,ending)).
   { rewrite Input,Cursor,U_W,Z.mod_small by lia;rewrite Nat2Z.id;exact Rest. }
   rewrite Kind in KindMiddle;rewrite Width in WidthMiddle.
   destruct(IH base(record::acc)false records ending SizeMiddle ReadyMiddle ListsMiddle KindMiddle WidthMiddle HeaderMiddle VectorMiddle ltac:(constructor;assumption)Next)
   as[total[Returned[FinalVector[FinalLimits[Count[LastPreserved LastGrowth]]]]]];exists total;rewrite BaseMiddle in Returned;split;[exact Returned|split;[exact FinalVector|split;[exact FinalLimits|split]]].
   + cbn[List.length]in Count;lia.
   + split;[exact(rec_list_preserved_trans(heap s)(heap middle)(heap final)Preserved LastPreserved)|].
     rewrite LastGrowth,Growth,Nat2Z.inj_succ;lia.
Qed.
Print Assumptions checker_inductive_type_list_trace_limits.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveTypeListTraceLimits.v').write_text(TEXT)
    print('Generated complete inductive type list history hydration and recursive allocation lifetime.')

if __name__=='__main__':main()
