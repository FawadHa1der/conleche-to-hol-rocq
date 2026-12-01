#!/usr/bin/env python3
"""Complete original reserved initialization: all67names, three special values, flag and frontend retention."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLArenaMemory
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLArenaUniverseListSyntax AguaLFrontTenSourceState AguaLFrontLevelMeaning AguaLFrontFullMemoryExprTable
 AguaLRomNamePins AguaLRomNamesPins AguaLReservedPinFrame AguaCheckerSourceProgram AguaCheckerPinStage
 AguaCheckerReservedNameValues AguaCheckerReservedNamesMeaning AguaCheckerReservedTailMeaning AguaCheckerReservedWrites.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLArenaUniverseListSyntax AguaLFrontTenSourceState AguaLFrontLevelMeaning AguaLFrontFullMemoryExprTable
 AguaLRomNamePins AguaLRomNamesPins AguaLReservedPinFrame.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerPinROM
 checkerReservedPrimaryNames checkerReservedInductiveNames.
Theorem checker_reserved_names_transfer before after base names:
 (forall index name,NamePinAt before index name->NamePinAt after index name)->
 NamesPinned before base names->NamesPinned after base names.
Proof.
 intros Frame;revert base;induction names as[|name rest IH];intros base Pinned;[exact I|].
 destruct Pinned as[Head Tail];split;[exact(Frame _ _ Head)|exact(IH _ Tail)].
Qed.
Theorem checker_reserved_primary_safe:ReservedNameSlotsSafe(W 1)(List.length checkerReservedPrimaryNames).
Proof. apply reserved_names_safe_range;change(0<1)%Z||change(1+51<wordModulus)%Z||change(1+51<=52\/55<=1)%Z;unfold wordModulus;lia. Qed.
Theorem checker_reserved_inductive_safe:ReservedNameSlotsSafe(W 55)(List.length checkerReservedInductiveNames).
Proof. apply reserved_names_safe_range;change(0<55)%Z||change(55+16<wordModulus)%Z||change(55+16<=52\/55<=55)%Z;unfold wordModulus;lia. Qed.
Theorem checker_reserved_complete fuel names levels lists graph persistent scratch s values final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 bytes(heap s)244=checkerPinROM++skipn(List.length checkerPinROM)(bytes(heap s)244)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_reserved_pins"[]s=Ok(values,final)->
 values=[W 0]/\exists names' levels' lists' graph',
 NameViewsExtend names names'/\LevelViewsExtend levels levels'/\UniverseListViewsExtend lists lists'/\ExprViewsExtend graph graph'/\
 TenSourceState names' levels' lists' graph' persistent scratch(heap final)handles nameHandles levelHandles st/\
 NamesPinned(heap final)(W 1)checkerReservedPrimaryNames/\NamesPinned(heap final)(W 55)checkerReservedInductiveNames/\
 (forall nf lf,denoteMemoryUniverseList levels'(heap final)nf lf(readWord(heap final)(tier0 128)(W 52))=Some[])/\
 FrontLevelMeaning levels'(heap final)(readWord(heap final)(tier0 128)(W 53))Syntax.LZero/\
 (exists nf lf,FullMemoryExprMeaning levels' graph'(heap final)nf lf(readWord(heap final)(tier0 128)(W 54))(Syntax.ESort(Syntax.LSucc Syntax.LZero)))/\
 readWord(heap final)(tier0 128)(W 0)=W 1.
Proof.
 intros Before Input Run.
 destruct(checker_reserved_names_meaning fuel names levels lists graph persistent scratch s values final handles nameHandles levelHandles st Before Input Run)
 as(k & names' & mid & signal & last & Fuel & Values & Final & Names & Mid & Primary & Inductive & Bytes & Cursor & Tail).
 destruct(checker_reserved_tail_meaning names' levels lists graph persistent scratch k mid signal last handles nameHandles levelHandles st Mid Tail)
 as(lists' & levels' & graph' & listValue & zeroValue & sortValue & ready & Lists & Levels & Exprs & Ready & Empty & Zero & Sort & Pins & L1 & L2 & L4 & Writes).
 assert(Empty':forall nf lf,denoteMemoryUniverseList levels'(heap ready)nf lf(locals ready 1)=Some[]).
 { intros nf lf;rewrite L1;exact(Empty nf lf). }
 assert(Zero':FrontLevelMeaning levels'(heap ready)(locals ready 2)Syntax.LZero).
 { rewrite L2;exact Zero. }
 assert(Sort':exists nf lf,FullMemoryExprMeaning levels' graph'(heap ready)nf lf(locals ready 4)(Syntax.ESort(Syntax.LSucc Syntax.LZero))).
 { rewrite L4;exact Sort. }
 destruct(checker_reserved_writes names' levels' lists' graph' persistent scratch k ready signal last handles nameHandles levelHandles st Ready Empty' Zero' Sort' Writes)
 as(Signal & Last & EmptyFinal & ZeroFinal & SortFinal & Flag & Named).
 subst signal final;cbn[retVal]in Values;split;[exact Values|].
 exists names',levels',lists',graph';split;[exact Names|split;[exact Levels|split;[exact Lists|split;[exact Exprs|split;[exact Last|]]]]].
 split.
 - exact(Named(W 1)checkerReservedPrimaryNames checker_reserved_primary_safe
   (checker_reserved_names_transfer(heap mid)(heap ready)(W 1)checkerReservedPrimaryNames Pins Primary)).
 - split.
   + exact(Named(W 55)checkerReservedInductiveNames checker_reserved_inductive_safe
     (checker_reserved_names_transfer(heap mid)(heap ready)(W 55)checkerReservedInductiveNames Pins Inductive)).
   + split;[exact EmptyFinal|split;[exact ZeroFinal|split;[exact SortFinal|exact Flag]]].
Qed.
Print Assumptions checker_reserved_complete.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedComplete.v').write_text(TEXT)
 print('Generated complete original reserved initializer source correspondence.')
if __name__=='__main__':main()
