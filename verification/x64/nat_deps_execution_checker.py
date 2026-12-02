#!/usr/bin/env python3
"""Connect original nat_op_deps invocation to its checked literal dispatch."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    text = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLRomNamesPins AguaLHoistFrame AguaLHoistNamesFrame
 AguaLNatDepsReads AguaLNatDepsDispatch AguaCheckerNatPins AguaCheckerNatPinsNamed
 AguaCheckerNatPinValues AguaCheckerReservedNameValues AguaCheckerNatDepsShape AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLRomNamesPins AguaLHoistFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord
 AguaLNatDepsReads.reads AguaLNatDepsDispatch.dispatch.
Theorem checker_nat_deps_entry graph fuel query name s values final:
 NameStores graph(heap s)->NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 FrontNameMeaning(heap s)query name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_deps"[query]s=Ok(values,final)->
 exists innerFuel base middle signal last,
 base=readWord(heap s)(tier0 1)(W 200)/\U base+21<wordModulus/\
 NamedVector middle base checkerNatPinNames/\NameStores graph middle/\
 NamesPinned middle(W 1)checkerReservedPrimaryNames/\FrontNameMeaning middle query name/\
 HoistFrame(heap s)middle/\readWord middle(tier0 1)(W 200)=add base(W 21)/\
 (forall address,U address<U base->readWord middle(tier0 200)address=readWord(heap s)(tier0 200)address)/\
 values=retVal signal/\final=State(heap last)(locals s)/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram innerFuel)
  (AguaLNatDepsDispatch.dispatch "iw_alloc" checkerNatDepsArms)
  (AguaLNatDepsReads.loadedAll(setLoc(State middle(localsInit[query]))1 base)0 15)=Ok(signal,last).
Proof.
 intros Stores Pins Query Run.
 destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_deps"
  (FunDecl 1 18 checkerNatDepsBody)[query]s values final checker_nat_deps_lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerNatDepsBody
  (State(heap s)(localsInit[query]))=Ok(signal,last))in Body.
 cbn[checkerNatDepsBody step evalArgs bind]in Body.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_pins"[]
  (State(heap s)(localsInit[query])))as[[returned mid]|failure]eqn:Call;cbn[bind]in Body;[|discriminate].
 destruct(checker_nat_pins_named graph fuel(State(heap s)(localsInit[query]))returned mid Stores Pins Call)
  as(base & Returned & Locals & Vector & Frame & MiddleStores & MiddlePins & Top).
 destruct(checker_nat_pins_vector fuel(State(heap s)(localsInit[query]))returned mid Call)
  as(other & OtherReturned & OtherLocals & Base & Room & NoWrap & Written & Reads & OtherTop & Prefix & OtherFrame).
 rewrite Returned in OtherReturned;injection OtherReturned as Same;subst other returned.
 destruct mid as[middle middleLocals];cbn[locals heap]in Locals,Vector,Frame,MiddleStores,MiddlePins,Top,Base,Prefix.
 subst middleLocals.
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (AguaLNatDepsReads.reads 0 15(AguaLNatDepsDispatch.dispatch "iw_alloc" checkerNatDepsArms))
  (setLoc(State middle(localsInit[query]))1 base)=Ok(signal,last))in Body.
 pose proof(AguaLNatDepsReads.execution AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  15 0(AguaLNatDepsDispatch.dispatch "iw_alloc" checkerNatDepsArms)
  (setLoc(State middle(localsInit[query]))1 base)signal last Body)as Dispatch.
 exists fuel,base,middle,signal,last.
 split;[exact Base|split;[exact NoWrap|split;[exact Vector|split;[exact MiddleStores|split;[exact MiddlePins|split]]]]].
 - exact(AguaLHoistNamesFrame.name graph(heap s)middle query name Frame Stores Query).
 - split;[exact Frame|split;[exact Top|split;[exact Prefix|split;[exact Values|split;assumption]]]].
Qed.
Print Assumptions checker_nat_deps_entry.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNatDepsEntry.v').write_text(text)
    dispatch = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax NatOperationChecks X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLArenaNameGraph AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLHoistFrame
 AguaLNatDepsBranch AguaLNatDepsBranchValues AguaLNatDepsReads AguaLNatDepsChoice AguaLNatDepsDispatch
 AguaCheckerIwAlloc AguaCheckerNatPinValues AguaCheckerNatDepsShape AguaCheckerNatDepsChoice
 AguaCheckerNatDepsLoaded AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLPinVectorMeaning AguaLHoistFrame AguaLNatDepsReads.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_nat_deps_dispatch graph fuel s name signal final:
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamedVector(heap s)(locals s 1)checkerNatPinNames->FrontNameMeaning(heap s)(locals s 0)name->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (AguaLNatDepsDispatch.dispatch "iw_alloc" checkerNatDepsArms)(loadedAll s 0 15)=Ok(signal,final)->
 (NatOperationChecks.natOpDeps name=[]/\signal=Returned[W 0;W 0]/\final=loadedAll s 0 15)\/
 exists base,signal=Returned[base;W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name)))]/\
 base=readWord(heap s)(tier0 1)(W 200)/\
 U base+Z.of_nat(List.length(NatOperationChecks.natOpDeps name))<wordModulus/\
 NamedVector(heap final)base(NatOperationChecks.natOpDeps name)/\HoistFrame(heap s)(heap final)/\
 readWord(heap final)(tier0 1)(W 200)=add base(W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name))))/\
 words(heap final)(tier0 128)=words(heap s)(tier0 128).
Proof.
 intros Stores Closed Vector Query Run.
 pose proof(checker_nat_deps_loaded_choice graph s name Stores Closed Vector Query)as Choice.
 destruct(AguaLNatDepsDispatch.execution AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  "iw_alloc" checkerNatDepsArms(loadedAll s 0 15)signal final Run)
  as[[NoSelection[Signal Final]]|[indices[HasSelection Branch]]].
 - assert(NoChoice:AguaLNatDepsChoice.byName checkerNatDepsName name checkerNatDepsArms=None).
   { rewrite <-Choice;exact NoSelection. }
   pose proof(checker_nat_deps_name_list name)as Names;rewrite NoChoice in Names.
   left;split;[symmetry;exact Names|exact(conj Signal Final)].
 - assert(Selected:AguaLNatDepsChoice.byName checkerNatDepsName name checkerNatDepsArms=Some indices).
   { rewrite <-Choice;exact HasSelection. }
   destruct(AguaLNatDepsChoice.selected checkerNatDepsName name checkerNatDepsArms indices Selected)as[key Member].
   pose proof(checker_nat_deps_name_list name)as Names;rewrite Selected in Names.
   pose proof checker_nat_deps_indices as Distinct;apply Forall_forall with(x:=(key,indices))in Distinct;[|exact Member].
   pose proof checker_nat_deps_arm_counts as Count;apply Forall_forall with(x:=(key,indices))in Count;[|exact Member].
   cbn[snd]in Distinct,Count.
   assert(LoadedStores:NameStores graph(heap(loadedAll s 0 15))).
   { rewrite heap_preserved;exact Stores. }
   assert(Related:Forall2(FrontNameMeaning(heap(loadedAll s 0 15)))
    (map(locals(loadedAll s 0 15))indices)(checkerNatDepsNames indices)).
   { rewrite heap_preserved;exact(checker_nat_deps_loaded_values s key indices Vector Member). }
   destruct(AguaLNatDepsBranchValues.named graph AguaCheckerSourceProgram fuel "iw_alloc" indices
    (checkerNatDepsNames indices)(loadedAll s 0 15)signal final checker_iw_alloc_lookup LoadedStores
    Distinct Related Count Branch)as(base & Base & Signal & Room & Named & Frame & Top & Pins).
   assert(Length:List.length indices=List.length(NatOperationChecks.natOpDeps name)).
   { rewrite <-Names;unfold checkerNatDepsNames;rewrite map_length;reflexivity. }
   assert(Amount:AguaLNatDepsBranch.count indices=W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name)))).
   { unfold AguaLNatDepsBranch.count;rewrite Length;reflexivity. }
   rewrite Count,Length in Room;rewrite Amount in Signal,Top;rewrite Names in Named.
   rewrite heap_preserved in Base,Frame,Pins.
   right;exists base;exact(conj Signal(conj Base(conj Room(conj Named(conj Frame(conj Top Pins)))))).
Qed.
Print Assumptions checker_nat_deps_dispatch.
'''
    (args.output / 'AguaCheckerNatDepsDispatch.v').write_text(dispatch)
    named = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax NatOperationChecks X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLArenaNameGraph AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLRomNamesPins AguaLHoistFrame
 AguaLHoistNamesFrame AguaLHoistPinNamesFrame AguaLNatDepsReads AguaCheckerNatPinValues
 AguaCheckerReservedNameValues AguaCheckerNatDepsEntry AguaCheckerNatDepsDispatch AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLPinVectorMeaning AguaLRomNamesPins AguaLHoistFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_nat_deps_named graph fuel query name s values final:
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->FrontNameMeaning(heap s)query name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_deps"[query]s=Ok(values,final)->
 exists base,values=[base;W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name)))]/\
 locals final=locals s/\NamedVector(heap final)base(NatOperationChecks.natOpDeps name)/\
 HoistFrame(heap s)(heap final)/\NameStores graph(heap final)/\
 NamesPinned(heap final)(W 1)checkerReservedPrimaryNames/\
 (NatOperationChecks.natOpDeps name<>[]->
  U base+Z.of_nat(List.length(NatOperationChecks.natOpDeps name))<wordModulus/\
  exists originalBase,originalBase=readWord(heap s)(tier0 1)(W 200)/\
   U originalBase+21<wordModulus/\base=add originalBase(W 21)).
Proof.
 intros Stores Closed Pins Query Run.
 destruct(checker_nat_deps_entry graph fuel query name s values final Stores Pins Query Run)
  as(innerFuel & originalBase & middle & signal & last & Original & OriginalRoom & Vector & MiddleStores & MiddlePins
    & MiddleQuery & FirstFrame & Top & Prefix & Values & Final & Dispatch).
 destruct(checker_nat_deps_dispatch graph innerFuel(setLoc(State middle(localsInit[query]))1 originalBase)
  name signal last MiddleStores Closed Vector MiddleQuery Dispatch)
  as[[Empty[Signal Last]]|[base[Signal[Base[Room[Named[LastFrame[LastTop LastPins]]]]]]]].
 - subst signal last final;cbn[retVal]in Values.
   rewrite AguaLNatDepsReads.heap_preserved;cbn[heap locals].
   exists(W 0);rewrite Empty;cbn[List.length].
   split;[exact Values|split;[reflexivity|split]].
   + intros position selected Found;destruct position;discriminate.
   + split;[exact FirstFrame|split;[exact MiddleStores|split;[exact MiddlePins|]]].
     intro Impossible;exfalso;apply Impossible;reflexivity.
 - subst signal final;cbn[retVal]in Values;cbn[heap locals]in Base,LastFrame,LastPins.
   exists base;split;[exact Values|split;[reflexivity|split;[exact Named|split]]].
   + exact(AguaLHoistFrame.trans(heap s)middle(heap last)FirstFrame LastFrame).
   + split;[exact(AguaLHoistNamesFrame.stores graph middle(heap last)LastFrame MiddleStores)|split].
     * exact(AguaLHoistPinNamesFrame.ordered graph middle(heap last)(W 1)checkerReservedPrimaryNames
        MiddleStores LastFrame LastPins MiddlePins).
     * intro Nonempty;split;[exact Room|exists originalBase;split;[exact Original|split;[exact OriginalRoom|]]].
       rewrite Base;exact Top.
Qed.
Print Assumptions checker_nat_deps_named.
'''
    (args.output / 'AguaCheckerNatDepsNamed.v').write_text(named)
    ground = r'''(** The positive GroundVector fact is conditional on a nonempty source
    dependency list. The enclosing nat_op_record branch must supply that
    recognition fact; the actual default (0,0) remains a separate case. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax NatOperationChecks X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLArenaNameGraph AguaLFrontNameMeaning AguaLRomNamesPins AguaLHoistFrame AguaLHoistGroundVector
 AguaCheckerReservedNameValues AguaCheckerNatDepsChoice AguaCheckerNatDepsNamed AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLRomNamesPins AguaLHoistFrame AguaLHoistGroundVector.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_nat_deps_ground_vector graph fuel query name s values final stack total:
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->FrontNameMeaning(heap s)query name->
 NatOperationChecks.natOpDeps name<>[]->
 U stack+U total<=U(readWord(heap s)(tier0 1)(W 200))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_deps"[query]s=Ok(values,final)->
 exists base,values=[base;W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name)))]/\
 GroundVector(heap final)base(W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name))))
  stack total(NatOperationChecks.natOpDeps name)/\locals final=locals s/\
 HoistFrame(heap s)(heap final)/\NameStores graph(heap final)/\
 NamesPinned(heap final)(W 1)checkerReservedPrimaryNames.
Proof.
 intros Stores Closed Pins Query Nonempty StackBelow Run.
 destruct(checker_nat_deps_named graph fuel query name s values final Stores Closed Pins Query Run)
  as(base & Values & Locals & Named & Frame & FinalStores & FinalPins & Positive).
 destruct(Positive Nonempty)as[Room[originalBase[Original[OriginalRoom Base]]]].
 assert(Count:U(W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name))))=
  Z.of_nat(List.length(NatOperationChecks.natOpDeps name)))by(apply checker_nat_deps_source_count).
 assert(Step:U(add originalBase(W 21))=U originalBase+21).
 { rewrite add_unsigned;replace(U(W 21))with 21 by(vm_compute;reflexivity).
   apply Z.mod_small;pose proof(U_range originalBase);lia. }
 exists base;split;[exact Values|split].
 - constructor.
   + exact Count.
   + rewrite Count;lia.
   + rewrite Base,Step,Original;lia.
   + exact Named.
 - exact(conj Locals(conj Frame(conj FinalStores FinalPins))).
Qed.
Print Assumptions checker_nat_deps_ground_vector.
'''
    (args.output / 'AguaCheckerNatDepsGroundVector.v').write_text(ground)
    print('Generated the original dependency-call entry and exact dispatch boundary.')


if __name__ == '__main__':
    main()
