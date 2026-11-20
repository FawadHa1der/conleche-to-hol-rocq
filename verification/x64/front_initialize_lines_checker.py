#!/usr/bin/env python3
"""Connect real initialization and whole name/level lines without caller-supplied arena invariants."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
EXTRA=r'''From ConLeche Require Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontInitializedPool AguaCheckerFrontWholeNameArena AguaCheckerFrontWholeLevelArena.
Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables.
Local Opaque checkerTable checkerCapacitySlots.
'''
def theorem(which):
 cap=which.capitalize();is_name=which=='name';outnames="names'"if is_name else"names";outlevels="levels"if is_name else"levels'"
 handles="[(i,value);(0%nat,nameValue)],[(0%nat,levelValue)]"if is_name else"[(0%nat,nameValue)],[(i,value);(0%nat,levelValue)]"
 return f'''Theorem checker_initialized_{which}_line input pins mode modeValue saved initFuel initReturned ready fuel cursor i record ending returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(initReturned,ready)->
 Z.of_nat(List.length input)+4<wordModulus->(checkerLineRecBudget(heap ready)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(map(fun b=>Z.to_nat(UB b))input)(Z.to_nat(U cursor))=Success(ScanTypes.LR{cap} i record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]ready=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\\locals final=saved/\\exists names levels nameHandles levelHandles st',
 applyLine StateD_init(source{cap}Line i record)=inr st'/\\NameLevelState names levels(heap final)/\\
 FrontNameTable(heap final)nameHandles(st_names st')/\\FrontLevelTable levels(heap final)levelHandles(st_levels st')/\\
 st_exprs st'=st_exprs StateD_init/\\st_decls st'=st_decls StateD_init.
Proof.
 intros Caps Init Size Enough Parsed Run.
 destruct(checker_front_initialized input pins mode modeValue saved initFuel initReturned ready Caps Init)
 as[InitialReturn[InitialLocals[Input[Pool[Bounded[names[levels[nameValue[levelValue[State[Names Levels]]]]]]]]]]].
 assert(SizeReady:Z.of_nat(List.length(AguaL.bytes(heap ready)243))+4<wordModulus)by(rewrite Input;exact Size).
 assert(ParsedReady:ScanFastLineNatural.scanLineFwd(frontInput(heap ready))(Z.to_nat(U cursor))=Success(ScanTypes.LR{cap} i record)ending).
 {{ unfold frontInput;rewrite Input;exact Parsed. }}
 destruct(checker_front_line_{which}_arena names levels fuel ready cursor i record ending returned final
 [(0%nat,nameValue)][(0%nat,levelValue)]StateD_init SizeReady Enough ParsedReady {'Pool Bounded 'if is_name else''}State Names Levels Run)
 as[Return[Locals[{"names'"if is_name else"levels'"}[value[st'[Apply[Extend[StateFinal[NamesFinal[LevelsFinal[Expressions Declarations]]]]]]]]]]].
 split;[exact Return|];split;[rewrite Locals;exact InitialLocals|].
 exists {outnames},{outlevels},{handles},st'.
 split;[exact Apply|];split;[exact StateFinal|];split;[exact NamesFinal|];split;[exact LevelsFinal|];auto.
Qed.
Print Assumptions checker_initialized_{which}_line.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for which in ['name','level']:
  (a.output/('AguaCheckerFrontInitialized'+which.capitalize()+'Line.v')).write_text(HEADER+EXTRA+theorem(which))
 print('Generated initialized whole name/level line acceptance without supplied arena invariants.')
if __name__=='__main__':main()
