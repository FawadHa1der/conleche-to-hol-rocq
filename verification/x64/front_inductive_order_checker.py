#!/usr/bin/env python3
"""Bind original constructor ordering and allocation to exact source ordering and physical records."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Frontend ExportC X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLFrontTenSourceState
 AguaLFrontInductiveWorkCode AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorLimits AguaLFrontInductiveNameVectorSearch
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorStored AguaLFrontInductiveMapSource AguaLFrontInductiveVectorOwnership
 AguaLFrontInductiveOrderCode AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderInputs AguaLFrontInductiveOrderListings
 AguaLFrontInductiveOrderResult AguaLInductiveOrder AguaCheckerFrontInductiveOrderCtor AguaCheckerFrontInductiveWorkspace AguaCheckerSourceProgram @PARTS@.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLFrontTenSourceState
 AguaLFrontInductiveWorkCode AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorLimits AguaLFrontInductiveNameVectorSearch
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorStored AguaLFrontInductiveMapSource AguaLFrontInductiveVectorOwnership
 AguaLFrontInductiveOrderCode AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderInputs AguaLFrontInductiveOrderListings
 AguaLFrontInductiveOrderResult AguaLInductiveOrder.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_order_in_definition:AguaCheckerSourceFn@INNER@=exactViOrderIn.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_order_go_definition:AguaCheckerSourceFn@GO@=exactViOrderGo.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_order_definition:AguaCheckerSourceFn@ORDER@=exactViOrder.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_order_in_lookup:lookup AguaCheckerSourceProgram "vi_order_in"=Some exactViOrderIn.
Proof. rewrite <-checker_inductive_order_in_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_order_go_lookup:lookup AguaCheckerSourceProgram "vi_order_go"=Some exactViOrderGo.
Proof. rewrite <-checker_inductive_order_go_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_order_lookup:lookup AguaCheckerSourceProgram "vi_order"=Some exactViOrder.
Proof. rewrite <-checker_inductive_order_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_order names levels lists graph persistent scratch fuel s params budget typeBase types ownerBase owners flatBase listed nameBase ctorNames ctorBase records
 handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->WorkReady(heap s)71->
 TypeVector(heap s)typeBase types->CtorVector(heap s)ctorBase records->Forall CtorLimits records->
 NameVector(heap s)ownerBase owners->VectorOwned(heap s)ownerBase(List.length owners)->
 NameVector(heap s)flatBase(List.concat listed)->VectorOwned(heap s)flatBase(List.length(List.concat listed))->
 NameVector(heap s)nameBase ctorNames->VectorOwned(heap s)nameBase(List.length ctorNames)->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(typeCV record)))types=inr owners->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(ctorCV record)))records=inr ctorNames->
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.name(ExportC.stateLk raw))(typeCtors record))types=inr listed->
 List.length(List.concat listed)=List.length ctorNames->Z.of_nat(List.length types)<wordModulus->Z.of_nat(List.length records)<wordModulus->
 Z.of_nat params<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_order"[typeBase;W(Z.of_nat(List.length types));ownerBase;flatBase;nameBase;ctorBase;W(Z.of_nat(List.length records));budget;W(Z.of_nat params)]s=Ok(returned,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)typeBase types/\CtorVector(heap final)ctorBase records/\
 exists output ordered pointers,returned=[output]/\OrderProtected(heap s)(heap final)output(List.length records)/\
 ExportC.orderCtors(ExportC.stateLk raw)params ctorNames records owners listed=inr ordered/\
 Forall2(CtorPointer ctorBase records)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length records/\
 (forall index record,nth_error ordered index=Some record->
 RecordOwned(heap final)(readWord(heap final)(tier0 71)(add output(W(Z.of_nat index))))(W 10)/\
 CtorStored(heap final)(readWord(heap final)(tier0 71)(add output(W(Z.of_nat index))))record).
Proof.
 intros State Closed Ready Types Records Limits Owners OwnersOwned Flat FlatOwned Names NamesOwned OwnerSource CtorSource ListedSource FlatCount TypeBound CtorBound ParamsBound Run.
 pose proof(source_map_length _ _ _ OwnerSource)as OwnerCount.
 pose proof(source_map_length _ _ _ CtorSource)as CtorCount.
 pose proof(source_listed_counts _ _ _ ListedSource)as Counts.
 assert(CountBound:Z.of_nat(List.length ctorNames)<wordModulus)by lia.
 rewrite CtorCount in Run.
 destruct(inductive_order AguaCheckerSourceProgram names levels lists graph persistent scratch params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw
 typeBase types ownerBase owners flatBase listed checker_inductive_order_lookup checker_inductive_order_go_lookup checker_inductive_order_in_lookup(checker_work_allocate_lookup false)
 fuel s returned final
 (fun output=>checker_inductive_order_ctor names levels lists graph persistent scratch(heap s)output params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw
 State Closed Names NamesOwned Records Limits(eq_sym CtorCount)CountBound ParamsBound)
 State Ready Types Owners OwnersOwned Flat FlatOwned Counts(eq_sym OwnerCount)FlatCount TypeBound CountBound Run)
 as[Locals[output[ordered[pointers[Returned[Protected[Ordered[Pointers[Prefix Length]]]]]]]]].
 assert(FinalRecords:CtorVector(heap final)ctorBase records)by(exact(order_input_ctors _ _ _ _ _ _ Protected Records)).
 split;[exact Locals|split].
 - exact(order_input_state names levels lists graph persistent scratch(heap s)(heap final)output(List.length ctorNames)handles nameHandles levelHandles raw Protected State).
 - split;[exact(order_input_types _ _ _ _ _ _ Protected Types)|split;[exact FinalRecords|]].
   exists output,ordered,pointers;split;[exact Returned|split;[rewrite CtorCount;exact Protected|split;[exact Ordered|split;[exact Pointers|split;[exact Prefix|split]]]]].
   + pose proof(paired_length _ _ _ Pointers);lia.
   + intros index record Found;exact(ordered_record_at(heap final)output ctorBase records pointers ordered index record FinalRecords Prefix Pointers Found).
Qed.
Print Assumptions checker_inductive_order.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    indices = {key: next(i for i, f in enumerate(functions) if f[0] == name)
               for key, name in [('INNER', 'vi_order_in'), ('GO', 'vi_order_go'), ('ORDER', 'vi_order')]}
    text = TEXT.replace('@PARTS@', ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({n // 32 for n in indices.values()})))
    for key, index in indices.items():
        text = text.replace('@' + key + '@', f'{index:04d}')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveOrder.v').write_text(text)
    print('Generated exact original constructor ordering, allocation and physical output records.')

if __name__ == '__main__':
    main()
