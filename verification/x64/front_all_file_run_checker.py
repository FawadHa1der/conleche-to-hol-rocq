#!/usr/bin/env python3
"""Connect original initialized front_run to the rich interleaved complete declaration file and complete physical arena."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLFrontInitialLiteralGraph AguaLArenaUniverseListGraph AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontAllFileRecord AguaLFrontAllFileInput AguaLFrontAllFileParse AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode
 AguaLFrontRunCode AguaLFrontRunInitialization AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontRunInitialized
 AguaCheckerFrontInitializedTenSource AguaCheckerFrontInitializedParams AguaCheckerFrontInitializedDeclarationArena
 AguaCheckerFrontInitializedScratch AguaCheckerFrontInitializedWorkSmall AguaCheckerFrontAllFileRunTail AguaCheckerFrontBasicLoopBudget AguaCheckerByteFrame.
Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLArenaExprGraph AguaLFrontInitialLiteralGraph
 AguaLArenaUniverseListGraph AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontAllFileRecord AguaLFrontAllFileInput
 AguaLFrontAllFileParse AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontRunCode AguaLFrontRunInitialization.
Local Opaque checkerTable checkerCapacitySlots U W add.
Theorem checker_front_run_all_file_source input pins mode modeValue saved records fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 Z.of_nat(List.length input)+4<wordModulus->
 AllFileInputLines(map(fun b=>Z.to_nat(UB b))input)0 records->
 (checkerLineRecBudget(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)+List.length records+4<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0]/\locals final=saved/\exists names levels lists graph persistent scratch handles nameHandles levelHandles raw rich,
 applyAllFileLines StateD_init records=inr rich/\Utf8State raw rich/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(st_decls raw)/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\AguaL.bytes(heap final)243=input.
Proof.
 intros Caps Size Parsed Enough Run.
 set(initial:=presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)in *.
 destruct(front_run_memory_initialization AguaCheckerSourceProgram fuel "front_run" "front_init" "front_line" initial saved returned final checker_front_run_lookup Run)
 as[k[initValues[ready[signal[last[Fuel[Init[Tail[Return Final]]]]]]]]].
 destruct(checker_front_initialized_ten_source input pins mode modeValue(localsInit[])k initValues ready Caps Init)
 as(InitReturn & InitLocals & Input & names & levels & nameValue & levelValue & Initial).
 destruct(checker_front_initialized_params input pins mode modeValue(localsInit[])k initValues ready Caps Init)as[_[_ Ready]].
 pose proof(checker_front_initialized_declaration_arena input pins mode modeValue(localsInit[])k initValues ready levels Init)as Empty.
 assert(Arena:FullDeclarationArena levels(heap ready)[]).
 { destruct Empty as[Count Rows];split;[exact Count|intros index declaration Read;destruct index;discriminate]. }
 pose proof(checker_front_init_scratch_flag input pins mode modeValue(localsInit[])k initValues ready Init)as Flag.
 destruct(checker_front_initialized_work_small input pins mode modeValue(localsInit[])k initValues ready Caps Init)as[Small70 Small71].
 subst initValues fuel.
 pose proof(@checker_source_byte_frame k "front_init"[](State initial(localsInit[]))[W 0]ready Init 243%nat)as Bytes.
 cbn[heap]in Bytes.
 assert(Source:frontInput(heap(setLocs ready[1%nat][W 0]))=map(fun b=>Z.to_nat(UB b))input).
 { change(frontInput(heap ready)=map(fun b=>Z.to_nat(UB b))input);unfold frontInput;rewrite Input;reflexivity. }
 assert(Cursor:locals(setLocs ready[1%nat][W 0])0=W(Z.of_nat 0)).
 { cbn[setLocs setLoc locals Nat.eqb hd tl];rewrite InitLocals;reflexivity. }
 assert(ReadySize:Z.of_nat(List.length(AguaL.bytes(heap(setLocs ready[1%nat][W 0]))243))+4<wordModulus).
 { change(Z.of_nat(List.length(AguaL.bytes(heap ready)243))+4<wordModulus);rewrite Input;exact Size. }
 assert(ReadyEnough:(checkerLineRecBudget(heap(setLocs ready[1%nat][W 0]))+List.length records+4<=Datatypes.S k)%nat).
 { change(checkerLineRecBudget(heap ready)+List.length records+4<=Datatypes.S k)%nat.
   rewrite(checker_line_budget_input initial(heap ready)Bytes);exact Enough. }
 destruct(checker_front_run_all_file_tail(map(fun b=>Z.to_nat(UB b))input)0 records k(setLocs ready[1%nat][W 0])signal last
 names levels emptyUniverseListGraph emptyExprGraph emptyLiteralRaw emptyLiteralRaw[][(0%nat,nameValue)][(0%nat,levelValue)]StateD_init StateD_init
 Parsed Source Cursor ltac:(change(0<wordModulus);reflexivity)ReadySize ReadyEnough Initial utf8_state_init Ready Arena Flag Small70 Small71 Tail)
 as(Signal & finalNames & finalLevels & lists & graph & persistent & scratch & handles & nameHandles & levelHandles & raw & rich & Fold & Utf8 & Last & ReadyFinal & ArenaFinal & FlagFinal & Small70Final & Small71Final & FinalInput).
 subst signal final;cbn[retVal]in Return;split;[exact Return|split;[reflexivity|]].
 exists finalNames,finalLevels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,rich.
 split;[exact Fold|split;[exact Utf8|split;[exact Last|split;[exact ReadyFinal|split;[exact ArenaFinal|split;[exact FlagFinal|split;[exact Small70Final|split;[exact Small71Final|]]]]]]]].
 cbn[heap];rewrite FinalInput;exact Input.
Qed.
Theorem checker_front_run_all_file_checked parseFuel input pins mode modeValue saved records fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 Z.of_nat(List.length input)+4<wordModulus->
 scanAllFileInput parseFuel(map(fun b=>Z.to_nat(UB b))input)0=Some records->
 (checkerLineRecBudget(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)+List.length records+4<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0]/\locals final=saved/\exists names levels lists graph persistent scratch handles nameHandles levelHandles raw rich,
 applyAllFileLines StateD_init records=inr rich/\Utf8State raw rich/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(st_decls raw)/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\AguaL.bytes(heap final)243=input.
Proof.
 intros Caps Size Parsed Enough Run;exact(checker_front_run_all_file_source input pins mode modeValue saved records fuel returned final
 Caps Size(scan_all_file_input_sound parseFuel(map(fun b=>Z.to_nat(UB b))input)0 records Parsed)Enough Run).
Qed.
Print Assumptions checker_front_run_all_file_source.
Print Assumptions checker_front_run_all_file_checked.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontAllFileRun.v').write_text(HEADER+TEXT)
 print('Generated original initialized front_run to exact rich interleaved declaration file and full physical arena.')
if __name__=='__main__':main()
