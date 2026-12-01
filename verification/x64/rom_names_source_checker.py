#!/usr/bin/env python3
"""Refine the original complete reserved-name traversal and preserve the frontend."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLBceState
 AguaLArenaNameGraphExtension AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontLowArrayFrame AguaLFrontLowArrayState
 AguaLRomNameCode AguaLRomNamesExecution AguaLRomNameModel AguaLRomNamesModel
 AguaCheckerSourceProgram AguaCheckerRomNameDefinition AguaCheckerByteFrame AguaCheckerRomNameSource.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontLowArrayFrame AguaLFrontLowArrayState
 AguaLRomNameCode AguaLRomNamesExecution AguaLRomNameModel AguaLRomNamesModel.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub romNameDecode romNamesDecode.
Theorem checker_rom_names_source fuel:forall names levels lists graph persistent scratch s start count base values final handles nameHandles levelHandles st,
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_names_to"[start;count;base]s=Ok(values,final)->
 exists names' decoded next,values=[next]/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 romNamesDecode fuel(bytes(heap s)244)start count=Some(decoded,next).
Proof.
 induction fuel as[|fuel IH];intros names levels lists graph persistent scratch s start count base values final handles nameHandles levelHandles st Before Run.
 - destruct(rom_names_entry AguaCheckerSourceProgram "rom_names_to" "rom_name"0 s start count base values final checker_rom_names_to_lookup Run)
 as[k[signal[last[Fuel Rest]]]];discriminate.
 - destruct(rom_names_entry AguaCheckerSourceProgram "rom_names_to" "rom_name"(Datatypes.S fuel)s start count base values final checker_rom_names_to_lookup Run)
 as[k[signal[last[Fuel[Body[Values Final]]]]]].
 injection Fuel as Equal;subst k.
 destruct(eqb count(W 0))eqn:Empty.
 + rewrite(rom_names_empty AguaCheckerSourceProgram fuel "rom_names_to" "rom_name"(State(heap s)(localsInit[start;count;base]))Empty)in Body.
   injection Body as Signal Last;subst signal last final;cbn[retVal locals localsInit nth]in Values.
   exists names,[],start;split;[exact Values|split;[intros h node Old;exact Old|split;[exact Before|]]].
   cbn[romNamesDecode];rewrite Empty;reflexivity.
 + destruct(rom_names_nonempty AguaCheckerSourceProgram fuel "rom_names_to" "rom_name"(State(heap s)(localsInit[start;count;base]))signal last Empty Body)
   as[nameValues[nameAfter[returned[after[NameCall[Room[RestCall[Signal Last]]]]]]]].
   destruct(checker_rom_name_source fuel names levels lists graph persistent scratch(State(heap s)(localsInit[start;count;base]))start nameValues nameAfter
   handles nameHandles levelHandles st Before NameCall)
   as[value[names1[name[next[NameValues[Bound[NameViews[NameState[Meaning DecodeName]]]]]]]]].
   pose proof(@invoke_locals _ _ _ _ _ _ _ NameCall)as NameLocals.
   pose proof(@checker_source_byte_frame fuel "rom_name"[start](State(heap s)(localsInit[start;count;base]))nameValues nameAfter NameCall 244%nat)as NameBytes.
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
   destruct(IH names1 levels lists graph persistent scratch(romNamesAfterStore(romNamesAfterName nameAfter[value;next]))next(sub count(W 1))(add base(W 1))returned after
   handles nameHandles levelHandles st StoreState RestCall)
   as[names'[decoded[ending[Returned[RestViews[After DecodeRest]]]]]].
   assert(StoreBytes:bytes(heap(romNamesAfterStore(romNamesAfterName nameAfter[value;next])))244=bytes(heap s)244).
   { change(bytes(heap nameAfter)244=bytes(heap s)244);exact NameBytes. }
   rewrite StoreBytes in DecodeRest.
   subst returned signal last final;cbn[hd retVal]in Values.
   exists names',(name::decoded),ending;split;[exact Values|split;[intros h node Old;apply RestViews,NameViews;exact Old|split;[exact After|]]].
   cbn[romNamesDecode];rewrite Empty,DecodeName,DecodeRest;reflexivity.
Qed.
Print Assumptions checker_rom_names_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNamesSource.v').write_text(TEXT)
 print('Generated complete original reserved-name traversal source refinement.')
if __name__=='__main__':main()
