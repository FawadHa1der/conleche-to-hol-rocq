#!/usr/bin/env python3
"""Bind original nat_op_record, retaining both actually allocated name slices."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    _, functions = read_program(source)
    index = next(i for i, function in enumerate(functions) if function[0] == 'nat_op_record')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax CoreNative X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLNamedVectorPrefix AguaLRomNamesPins
 AguaLHoistFrame AguaLHoistNamesFrame AguaLNatRecordTail AguaLPinVectorCompose
 AguaCheckerReservedNameValues AguaCheckerNatOpNamesNamed AguaCheckerNatDivModNamesNamed
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations CoreNative X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLRomNamesPins AguaLHoistFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerNatRecordBody:=Seq(Call[1%nat;2%nat]"nat_div_mod_names"[])
 (Seq(Call[3%nat;4%nat]"nat_op_names"[])(AguaLNatRecordTail.tail "slice_has")).
Definition checkerNatRecordState query middle first second:=
 setLocs(setLocs(State middle(localsInit[query]))[1%nat;2%nat][first;W 8])[3%nat;4%nat][second;W 7].
Theorem checker_nat_record_definition:AguaCheckerSourceFn{index:04d}=FunDecl 1 7 checkerNatRecordBody.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_nat_record_lookup:lookup AguaCheckerSourceProgram "nat_op_record"=Some(FunDecl 1 7 checkerNatRecordBody).
Proof. rewrite <-checker_nat_record_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord.
Theorem checker_nat_record_entry graph fuel query name s values final:
 NameStores graph(heap s)->NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 FrontNameMeaning(heap s)query name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_record"[query]s=Ok(values,final)->
 exists innerFuel middle first second signal last,
 NameStores graph middle/\\NamesPinned middle(W 1)checkerReservedPrimaryNames/\\
 FrontNameMeaning middle query name/\\NamedVector middle first natDivModNames/\\NamedVector middle second natOpNames/\\
 HoistFrame(heap s)middle/\\first=readWord(heap s)(tier0 1)(W 200)/\\U first+15<wordModulus/\\
 readWord middle(tier0 1)(W 200)=add first(W 15)/\\
 values=retVal signal/\\final=State(heap last)(locals s)/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram innerFuel)(AguaLNatRecordTail.tail "slice_has")
  (checkerNatRecordState query middle first second)=Ok(signal,last).
Proof.
 intros Stores Pins Query Run.
 destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_record"
  (FunDecl 1 7 checkerNatRecordBody)[query]s values final checker_nat_record_lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerNatRecordBody
  (State(heap s)(localsInit[query]))=Ok(signal,last))in Body.
 cbn[checkerNatRecordBody step evalArgs bind]in Body.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_div_mod_names"[]
  (State(heap s)(localsInit[query])))as[[returned middle1]|failure]eqn:First;cbn[bind]in Body;[|discriminate].
 destruct(checker_nat_div_mod_names_named graph fuel(State(heap s)(localsInit[query]))returned middle1 Stores Pins First)
  as(first & FirstValues & FirstLocals & FirstVector & FirstFrame & FirstStores & FirstPins & FirstBase & FirstRoom & FirstTop & FirstPrefix).
 subst returned;destruct middle1 as[m1 l1];cbn[heap locals]in FirstLocals,FirstVector,FirstFrame,FirstStores,FirstPins,FirstTop;
  subst l1.
 match type of Body with
 |context[invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_names"[]?start]=>
  destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_names"[]start)
   as[[returned middle2]|failure]eqn:Second;cbn[bind]in Body;[|discriminate];
  destruct(checker_nat_op_names_named graph fuel start returned middle2 FirstStores FirstPins Second)
   as(second & SecondValues & SecondLocals & SecondVector & SecondFrame & SecondStores & SecondPins & SecondBase & SecondRoom & SecondTop & SecondPrefix)
 end.
 subst returned;destruct middle2 as[m2 l2];cbn[heap locals setLocs setLoc hd tl]in SecondLocals,SecondVector,SecondFrame,SecondStores,SecondPins,
  SecondBase,SecondTop,SecondPrefix;subst l2.
 assert(Next:U second=U first+8).
 {{ rewrite SecondBase,FirstTop,add_unsigned;replace(U(W 8))with 8 by(vm_compute;reflexivity).
   apply Z.mod_small;pose proof(U_range first);lia. }}
 assert(FirstRetained:NamedVector m2 first natDivModNames).
 {{ apply(AguaLNamedVectorPrefix.preserved graph m1 m2 first second natDivModNames FirstStores SecondFrame FirstVector).
   - change(U first+8<=U second);lia.
   - exact SecondPrefix. }}
 assert(Frame:HoistFrame(heap s)m2)by(exact(AguaLHoistFrame.trans(heap s)m1 m2 FirstFrame SecondFrame)).
 assert(Top:readWord m2(tier0 1)(W 200)=add first(W 15)).
 {{ rewrite SecondTop,SecondBase,FirstTop,add_assoc.
   change(add first(add(W(Z.of_nat 8))(W(Z.of_nat 7))))with(add first(W 15));reflexivity. }}
 exists fuel,m2,first,second,signal,last.
 split;[exact SecondStores|split;[exact SecondPins|split]].
 - exact(AguaLHoistNamesFrame.name graph(heap s)m2 query name Frame Stores Query).
 - split;[exact FirstRetained|split;[exact SecondVector|split;[exact Frame|split;[exact FirstBase|split;[lia|]]]]].
   split;[exact Top|split;[exact Values|split;[exact Final|exact Body]]].
Qed.
Print Assumptions checker_nat_record_entry.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNatRecordEntry.v').write_text(text)
    complete = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax CoreNative NatOperationChecks SourceNatDepsRecognition X64Words AguaL AguaLArenaMemory
 AguaLArenaNameStores AguaLArenaNameGraph AguaLFrontNameMeaning AguaLRomNamesPins AguaLHoistFrame AguaLNatRecordTail
 AguaCheckerReservedNameValues AguaCheckerSliceHas AguaCheckerNatRecordEntry AguaCheckerSourceProgram.
Import ListNotations CoreNative X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLRomNamesPins AguaLHoistFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_nat_record_source graph fuel query name s values final:
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->FrontNameMeaning(heap s)query name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_record"[query]s=Ok(values,final)->
 values=[if(Syntax.Name_mem name natDivModNames||Syntax.Name_mem name natOpNames)then W 1 else W 0]/\
 locals final=locals s/\HoistFrame(heap s)(heap final)/\NameStores graph(heap final)/\
 NamesPinned(heap final)(W 1)checkerReservedPrimaryNames/\
 exists base,base=readWord(heap s)(tier0 1)(W 200)/\U base+15<wordModulus/\
  readWord(heap final)(tier0 1)(W 200)=add base(W 15).
Proof.
 intros Stores Closed Pins Query Run.
 destruct(checker_nat_record_entry graph fuel query name s values final Stores Pins Query Run)
  as(innerFuel & middle & first & second & signal & last & FinalStores & FinalPins & FinalQuery & FirstVector & SecondVector
    & Frame & Base & Room & Top & Values & Final & Tail).
 destruct(AguaLNatRecordTail.execution graph AguaCheckerSourceProgram innerFuel "slice_has"
  (checkerNatRecordState query middle first second)name signal last checker_slice_has_lookup FinalStores Closed
  FinalQuery FirstVector ltac:(vm_compute;reflexivity)SecondVector ltac:(vm_compute;reflexivity)Tail)as[Heap Signal].
 change(heap last=middle)in Heap;subst signal final;cbn[retVal]in Values;cbn[heap locals];rewrite Heap.
 split;[exact Values|split;[reflexivity|split;[exact Frame|split;[exact FinalStores|split;[exact FinalPins|]]]]].
 exists first;exact(conj Base(conj Room Top)).
Qed.
Theorem checker_nat_record_recognized graph fuel query name s final:
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->FrontNameMeaning(heap s)query name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_record"[query]s=Ok([W 1],final)->
 NatOperationChecks.natOpDeps name<>[].
Proof.
 intros Stores Closed Pins Query Run.
 pose proof(proj1(checker_nat_record_source graph fuel query name s[W 1]final Stores Closed Pins Query Run))as Value.
 apply SourceNatDepsRecognition.nonempty.
 destruct(Syntax.Name_mem name natDivModNames||Syntax.Name_mem name natOpNames)eqn:Recognized;[reflexivity|].
 discriminate.
Qed.
Print Assumptions checker_nat_record_source.
Print Assumptions checker_nat_record_recognized.
'''
    (args.output / 'AguaCheckerNatRecordSource.v').write_text(complete)
    print('Generated original nat_op_record entry and preserved earlier slice boundary.')


if __name__ == '__main__':
    main()
