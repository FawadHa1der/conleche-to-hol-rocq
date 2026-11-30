#!/usr/bin/env python3
"""Bind the complete initialized original inductive type list to strict typed source metadata and physical lifetime."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** The original initialized ind_list invocation hydrates the complete strict
    source IndTypeRec list into its actual ordered eleven-word physical vector. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveSizeCode AguaLFrontInductiveSizeExecution AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount AguaLFrontInductiveObjectListEntry
 AguaLFrontInductiveRecListEnvironment AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveFieldStoreFrame
 AguaLFrontInputList AguaLFrontSourceNatListWords ScanTypes ScanCursorResult ScanCursorIndTypeList
 AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeListSource AguaLFrontInductiveTypeListSourceEntry AguaCheckerSourceProgram AguaCheckerFrontInductiveTypeListTraceLimits AguaCheckerFrontInductiveObjectList
 AguaCheckerFrontInductiveFieldAlloc AguaCheckerFrontInductiveSize AguaCheckerFrontInductiveWorkspace AguaLFrontInductiveTypeLimits.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveSizeCode AguaLFrontInductiveSizeExecution AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount AguaLFrontInductiveObjectListEntry
 AguaLFrontInductiveRecListEnvironment AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveFieldStoreFrame
 AguaLFrontInputList AguaLFrontSourceNatListWords ScanTypes ScanCursorResult ScanCursorIndTypeList
 AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeListSource AguaLFrontInductiveTypeListSourceEntry AguaLFrontInductiveTypeLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_type_list_limits fuel s start returned final records ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)70->WorkReady(heap s)71->
 ScanCursorIndTypeList.scanIndTypes(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_list"[W(Z.of_nat start);W 0]s=Ok(returned,final)->
 exists base,returned=[base;W(Z.of_nat(List.length records));W(Z.of_nat ending)]/\
 U base=U(readWord(heap s)(tier0 70)(W 0))+1/\TypeVector(heap final)base records/\Forall TypeLimits records/\
 Z.of_nat(List.length records)<wordModulus/\RecListPreserved(heap s)(heap final)/\
 U(readWord(heap final)(tier0 70)(W 0))=U(readWord(heap s)(tier0 70)(W 0))+11*Z.of_nat(List.length records).
Proof.
 intros Size Ready Lists Parsed Run.
 destruct(type_list_source_entry _ _ _ _ Parsed)as[Start Source].
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(StartRange:Z.of_nat(Datatypes.S start)<wordModulus)by lia.
 apply invoke_body with(fd:=exactIndObjectList)in Run;[|exact checker_inductive_object_list_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indObjectListBody(State(heap s)(localsInit[W(Z.of_nat start);W 0]))=Ok(signal,last))in Body.
 destruct(ind_object_list_body AguaCheckerSourceProgram fuel(State(heap s)(localsInit[W(Z.of_nat start);W 0]))signal last Body)
 as[Bound[b[sizeValues[sized[allocationValues[allocated[objects[count[oldEnding[Byte[Open[SizeCall[Allocate[Trace[Signal Count]]]]]]]]]]]]]]].
 change(locals(State(heap s)(localsInit[W(Z.of_nat start);W 0]))1)with(W 0)in SizeCall,Allocate.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ SizeCall)|].
 rewrite(checker_inductive_size fuel(State(heap s)(localsInit[W(Z.of_nat start);W 0]))(W 0))in SizeCall.
 injection SizeCall as <- <-;change(indSizeValue(W 0))with(W 11)in Allocate;cbn[hd]in Allocate.
 destruct(checker_inductive_field_allocate fuel
 (setLoc(State(heap s)(localsInit[W(Z.of_nat start);W 0]))8(W 11))(W 0)(W 0)allocationValues allocated
 Ready Allocate)
 as(AllocatedLocals & base & Values & Fresh & Header & AllocatedReady & Block & AllocatedFrame & Prefix).
 change(indFieldAllocArray(W 0))with 70%nat in *;change(U(W 0))with 0 in Header.
 cbn[setLoc heap]in Header,Fresh,AllocatedFrame,Prefix;rewrite Z.add_0_r in Header.
 assert(Other:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 assert(AllocatedLists:WorkReady(heap allocated)71)by(eapply work_ready_frame;[exact AllocatedFrame|exact Other|exact Lists]).
 assert(AllocatedRead:forall index,readWord(heap allocated)(tier0 71)index=readWord(heap s)(tier0 71)index).
 { intro index;exact(work_read_frame _ _ _ 71 index AllocatedFrame Other). }
 subst allocationValues;cbn[hd]in Trace,Signal.
 set(ready:=setLoc(setLoc allocated 3 base)2(add(W(Z.of_nat start))(W 1))).
 change(IndObjectListTrace AguaCheckerSourceProgram ready objects signal last)in Trace.
 assert(ReadyHeap:heap ready=heap allocated)by reflexivity.
 assert(InitialPreserved:RecListPreserved(heap s)(heap ready)).
 { rewrite ReadyHeap;constructor;[exact AllocatedReady|exact AllocatedLists| | |exact Prefix| |].
   - rewrite Header;lia.
   - rewrite AllocatedRead;lia.
   - intros index IndexBound;apply AllocatedRead.
   - eapply word_store_widen;[|exact AllocatedFrame];cbn;intuition. }
 assert(ReadyKind:locals ready 1=W 0).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite AllocatedLocals;reflexivity. }
 assert(ReadyWidth:locals ready 8=W 11).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite AllocatedLocals;reflexivity. }
 assert(ReadyZero:locals ready 4=W 0).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite AllocatedLocals;reflexivity. }
 assert(ReadySize:Z.of_nat(List.length(AguaL.bytes(heap ready)243))<wordModulus).
 { rewrite ReadyHeap,(word_store_bytes _ _ _ AllocatedFrame);exact Size. }
 assert(ReadyCursor:Z.to_nat(U(locals ready 2))=Datatypes.S start).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite natural_increment,U_W,Z.mod_small by lia;apply Nat2Z.id. }
 assert(ReadyBase:locals ready 3=base)by reflexivity.
 assert(ReadyHeader:U(readWord(heap ready)(tier0 70)(W 0))=U base-1+11*Z.of_nat(List.length([]:list IndTypeRec))).
 { rewrite ReadyHeap,Header;cbn[List.length Nat2Z.inj_0];lia. }
 assert(ReadySource:typeListLoop(frontInput(heap ready))(Z.to_nat(U(locals ready 2)))[]true=Some(records,ending)).
 { rewrite ReadyCursor,ReadyHeap;unfold frontInput;rewrite(word_store_bytes _ _ _ AllocatedFrame);exact Source. }
 destruct(checker_inductive_type_list_trace_limits ready objects signal last Trace
 base[]true records ending ReadySize AllocatedReady AllocatedLists ReadyKind ReadyWidth ReadyHeader(type_vector_empty _ _)ltac:(constructor)ReadySource)
 as[total[Hydrated[Vector[Limits[Number[Preserved FinalHeader]]]]]].
 cbn[List.length Nat.add]in Number;rewrite ReadyBase in Hydrated.
 destruct(ind_object_trace_counter AguaCheckerSourceProgram ready objects signal last Trace ReadyZero)as[actualCount[actualEnding[Counter[CountValue Limit]]]].
 rewrite Hydrated,ReadyBase in Counter.
 assert(Total:total=actualCount)by congruence.
 assert(TotalWord:total=W(Z.of_nat(List.length records))).
 { rewrite Number,<-CountValue,<-Total;symmetry;apply W_U. }
 rewrite Hydrated in Returned;subst final;cbn[retVal]in Returned;rewrite TotalWord in Returned.
 exists base;split;[exact Returned|split;[exact Fresh|split;[exact Vector|split;[exact Limits|split;[rewrite Number;exact Limit|split]]]]].
 - exact(rec_list_preserved_trans(heap s)(heap ready)(heap last)InitialPreserved Preserved).
 - cbn[heap];rewrite FinalHeader,ReadyHeap,Header,Number;reflexivity.
Qed.
Print Assumptions checker_inductive_type_list_limits.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveTypeListLimits.v').write_text(TEXT)
    print('Generated complete initialized original inductive type list hydration and physical arena lifetime.')

if __name__=='__main__':main()
