#!/usr/bin/env python3
"""Derive exact names in the actual reserved pin vector from original traversal execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLBceState
 AguaLArenaNameGraphExtension AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontLowArrayFrame AguaLFrontLowArrayState
 AguaLRomNameCode AguaLRomNamesExecution AguaLRomNameModel AguaLRomNamesModel AguaLRomNamePins AguaLRomNamesPins
 AguaCheckerSourceProgram AguaCheckerRomNameDefinition AguaCheckerByteFrame AguaCheckerRomNameSource AguaCheckerRomNamePinFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaNameGraphExtension
 AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontLowArrayFrame AguaLFrontLowArrayState
 AguaLRomNameCode AguaLRomNamesExecution AguaLRomNameModel AguaLRomNamesModel AguaLRomNamePins AguaLRomNamesPins.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub romNameDecode romNamesDecode.
Theorem checker_rom_names_pins fuel:forall names levels lists graph persistent scratch s start count base values final handles nameHandles levelHandles st,
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 PinRange base count->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_names_to"[start;count;base]s=Ok(values,final)->
 exists names' decoded next,values=[next]/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 romNamesDecode fuel(bytes(heap s)244)start count=Some(decoded,next)/\
 NamesPinned(heap final)base decoded/\PinsBelow(heap s)(heap final)base.
Proof.
 induction fuel as[|fuel IH];intros names levels lists graph persistent scratch s start count base values final handles nameHandles levelHandles st Before Range Run.
 - destruct(rom_names_entry AguaCheckerSourceProgram "rom_names_to" "rom_name"0 s start count base values final checker_rom_names_to_lookup Run)
 as[k[signal[last[Fuel Rest]]]];discriminate.
 - destruct(rom_names_entry AguaCheckerSourceProgram "rom_names_to" "rom_name"(Datatypes.S fuel)s start count base values final checker_rom_names_to_lookup Run)
 as[k[signal[last[Fuel[Body[Values Final]]]]]].
 injection Fuel as Equal;subst k.
 destruct(eqb count(W 0))eqn:Empty.
 + rewrite(rom_names_empty AguaCheckerSourceProgram fuel "rom_names_to" "rom_name"(State(heap s)(localsInit[start;count;base]))Empty)in Body.
   injection Body as Signal Last;subst signal last final;cbn[retVal locals localsInit nth]in Values.
   exists names,[],start;split;[exact Values|split;[intros h node Old;exact Old|split;[exact Before|]]].
   split;[cbn[romNamesDecode];rewrite Empty;reflexivity|split;[exact I|intros index name Below Meaning;exact Meaning]].
 + destruct(rom_names_nonempty AguaCheckerSourceProgram fuel "rom_names_to" "rom_name"(State(heap s)(localsInit[start;count;base]))signal last Empty Body)
   as[nameValues[nameAfter[returned[after[NameCall[Room[RestCall[Signal Last]]]]]]]].
   destruct(checker_rom_name_source fuel names levels lists graph persistent scratch(State(heap s)(localsInit[start;count;base]))start nameValues nameAfter
   handles nameHandles levelHandles st Before NameCall)
   as[value[names1[name[next[NameValues[Bound[NameViews[NameState[Meaning DecodeName]]]]]]]]].
   pose proof(@invoke_locals _ _ _ _ _ _ _ NameCall)as NameLocals.
   pose proof(@checker_source_byte_frame fuel "rom_name"[start](State(heap s)(localsInit[start;count;base]))nameValues nameAfter NameCall 244%nat)as NameBytes.
   pose proof(checker_rom_name_pin_frame fuel[start](State(heap s)(localsInit[start;count;base]))nameValues nameAfter NameCall)as PinWords.
   assert(BeforeShared:NameLevelState names levels(heap s)).
   { exact(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before)). }
   assert(NameShared:NameLevelState names1 levels(heap nameAfter)).
   { exact(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ NameState)). }
   subst nameValues.
   change(romNameDecode fuel(bytes(heap s)244)start=Some(name,next))in DecodeName.
   assert(StoreState:TenSourceState names1 levels lists graph persistent scratch
   (heap(romNamesAfterStore(romNamesAfterName nameAfter[value;next])))handles nameHandles levelHandles st).
   { eapply low_array_source;[exact NameState|apply pin_store_low_arrays]. }
   assert(RestArgs:[locals(romNamesAfterName nameAfter[value;next])0;
   sub(locals(romNamesAfterName nameAfter[value;next])1)(W 1);
   add(locals(romNamesAfterName nameAfter[value;next])2)(W 1)]=[next;sub count(W 1);add base(W 1)]).
   { cbn[romNamesAfterName setLocs setLoc locals Nat.eqb hd tl];rewrite NameLocals;reflexivity. }
   rewrite RestArgs in RestCall.
   destruct(pin_range_next base count Range Empty)as[Sub[Add[NextRange Increase]]].
   assert(StoreHeap:heap(romNamesAfterStore(romNamesAfterName nameAfter[value;next]))=
   set64(heap nameAfter)(tier0 128)base value).
   { change(set64(heap nameAfter)(tier0 128)(locals nameAfter 2)value=set64(heap nameAfter)(tier0 128)base value).
     rewrite NameLocals;reflexivity. }
   assert(StoreRoom:bound base(words(heap nameAfter)(tier0 128))=true).
   { change(bound(locals nameAfter 2)(words(heap nameAfter)(tier0 128))=true)in Room;rewrite NameLocals in Room;exact Room. }
   assert(HeadStore:NamePinAt(heap(romNamesAfterStore(romNamesAfterName nameAfter[value;next])))base name).
   { rewrite StoreHeap;exact(name_pin_store names1 levels(heap nameAfter)base value name NameShared Meaning StoreRoom). }
   assert(BelowStore:PinsBelow(heap s)(heap(romNamesAfterStore(romNamesAfterName nameAfter[value;next])))base).
   { intros index old Below Old;rewrite StoreHeap.
     apply(pins_below_store names1 levels(heap nameAfter)base value NameShared index old Below).
     exact(name_pins_read_frame names names1 levels levels(heap s)(heap nameAfter)BeforeShared NameShared NameViews PinWords index old Old). }
   destruct(IH names1 levels lists graph persistent scratch(romNamesAfterStore(romNamesAfterName nameAfter[value;next]))next(sub count(W 1))(add base(W 1))returned after
   handles nameHandles levelHandles st StoreState NextRange RestCall)
   as(names' & decoded & ending & Returned & RestViews & After & DecodeRest & Pinned & RestBelow).
   assert(StoreBytes:bytes(heap(romNamesAfterStore(romNamesAfterName nameAfter[value;next])))244=bytes(heap s)244).
   { change(bytes(heap nameAfter)244=bytes(heap s)244);exact NameBytes. }
   rewrite StoreBytes in DecodeRest.
   subst returned signal last final;cbn[hd retVal]in Values.
   exists names',(name::decoded),ending;split;[exact Values|split;[intros h node Old;apply RestViews,NameViews;exact Old|split;[exact After|]]].
   split;[cbn[romNamesDecode];rewrite Empty,DecodeName,DecodeRest;reflexivity|split].
   * split;[exact(RestBelow base name Increase HeadStore)|exact Pinned].
   * intros index old Below Old;apply(RestBelow index old);[lia|exact(BelowStore index old Below Old)].
Qed.
Print Assumptions checker_rom_names_pins.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNamesPins.v').write_text(TEXT)
 print('Generated exact original reserved-vector name meanings.')
if __name__=='__main__':main()
