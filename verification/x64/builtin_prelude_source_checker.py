#!/usr/bin/env python3
"""Prove original frontend execution with retained physical graphs and declaration prefix."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontPreludePrefix AguaLFrontResetState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode
 AguaLFrontWorkSmallCalls AguaCheckerSourceProgram AguaCheckerFrontRetainedInitArena AguaCheckerFrontControlFlag.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontPreludePrefix AguaLFrontResetState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLFrontWorkSmallCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.

From ConLeche Require Import SourcePreludeParse AguaLArenaWriteRecordValue AguaLFrontIdGet AguaLFrontHighControlFrame AguaLFrontHighControlState
 AguaLFrontResetCode AguaLFrontResetFrame AguaLBuiltinPreludeCode AguaCheckerPreludeRetainedFrontend AguaCheckerBuiltinPreludeExecution
 AguaCheckerFrontResetState AguaCheckerByteFrame.
Import AguaLArenaWriteRecordValue AguaLFrontIdGet AguaLFrontHighControlFrame AguaLFrontHighControlState
 AguaLFrontResetCode AguaLFrontResetFrame AguaLBuiltinPreludeCode.
Local Opaque SourcePreludeParse.state frontResetMemory U W.
Theorem checker_builtin_prelude_source names levels lists graph persistent scratch fuel s returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState StateD_init)->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)[]->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"builtin_prelude"[]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' raw,
 Utf8State raw SourcePreludeParse.state/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)[][][](clearedSourceState raw)/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw)/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 List.length(st_decls raw)=11%nat/\readWord(heap final)(tier0 1)(W 240)=W 11/\
 (forall array,AguaL.bytes(heap final)array=AguaL.bytes(heap s)array).
Proof.
 intros Before Ready Arena Flag Small70 Small71 Run.
 destruct(checker_builtin_prelude_execution fuel s returned final Run)
 as[k[parsedValues[parsed[count[resetValues[resetFinal[Fuel[Parsed[CountRead[CountRoom[Reset[Returned Final]]]]]]]]]]]].
 destruct(checker_prelude_retained_frontend names levels lists graph persistent scratch k(State(heap s)(localsInit[]))parsedValues parsed
 Before Ready Arena Flag Small70 Small71 Parsed)
 as(ParsedReturn & ParsedLocals & names' & levels' & lists' & graph' & persistent' & scratch' & handles' & nameHandles' & levelHandles' & raw & Utf8 & After & ReadyAfter & ArenaAfter & FlagAfter & Small70After & Small71After & Eleven & BytesAfter).
 assert(CountValue:U count=11).
 { pose proof(proj1 ArenaAfter)as Count;unfold fullDeclarationCount in Count.
   rewrite(front_id_ld64 _ _ _ _ CountRead),Eleven in Count;exact Count. }
 assert(CountWord:count=W 11).
 { rewrite <-CountValue;symmetry;apply W_U. }
 set(marked:=preludeMarkedState parsed parsedValues count)in *.
 assert(Frame:HighControlFrame(heap parsed)(heap marked)).
 { unfold marked,preludeMarkedState;cbn[heap setHeap];apply high_control_write;vm_compute;discriminate. }
 pose proof(high_control_source names' levels' lists' graph' persistent' scratch'(heap parsed)(heap marked)
 handles' nameHandles' levelHandles' raw After Frame)as MarkedSource.
 pose proof(high_control_parameters _ _ Frame ReadyAfter)as MarkedReady.
 pose proof(high_control_declarations names' levels' lists' graph' persistent' scratch'(heap parsed)(heap marked)
 handles' nameHandles' levelHandles' raw(st_decls raw)After Frame ReadyAfter ArenaAfter)as MarkedArena.
 destruct(checker_front_reset_retained names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw
 k marked resetValues resetFinal MarkedSource MarkedReady MarkedArena Reset)
 as[ResetReturn[ResetLocals[ResetMemory[ResetSource[ResetReady ResetArena]]]]].
 split;[exact Returned|split;[rewrite Final;reflexivity|]].
 exists names',levels',lists',graph',persistent',scratch',raw.
 split;[exact Utf8|split;[rewrite Final;exact ResetSource|split;[rewrite Final;exact ResetReady|split;[rewrite Final;exact ResetArena|split]]]].
 - rewrite Final;cbn[heap];rewrite ResetMemory,reset_scratch_flag,(high_control_low _ _ Frame(W 1))by(vm_compute;reflexivity);exact FlagAfter.
 - split;[eapply work_small_call;[exact Run|exact Small70]|split;[eapply work_small_call;[exact Run|exact Small71]|split;[exact Eleven|split]]].
   + rewrite Final;cbn[heap];rewrite ResetMemory,reset_other_control by(unfold ResetControl;simpl;intuition discriminate).
     unfold marked,preludeMarkedState;cbn[heap setHeap];rewrite read_word_here by exact CountRoom;exact CountWord.
   + intro array;exact(@checker_source_byte_frame fuel "builtin_prelude"[]s returned final Run array).
Qed.
Print Assumptions checker_builtin_prelude_source.

'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerBuiltinPreludeSource.v').write_text(TEXT)
 print('Generated original retained frontend execution theorem.')
if __name__=='__main__':main()
