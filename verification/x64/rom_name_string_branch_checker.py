#!/usr/bin/env python3
"""Compose the actual ROM copy and string interning calls into exact name semantics."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLBceState AguaLArenaPool AguaLArenaNamePoolBytes
 AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLRomNameModel AguaCheckerSourceProgram AguaCheckerRomPutSource AguaCheckerRomPutNameBytes AguaCheckerReservedNameString.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaNameLevelState
 AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLRomNameModel.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_rom_name_string_branch names levels lists graph persistent scratch putFuel internFuel s pre start count putValues written returned final handles nameHandles levelHandles st parent:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 FrontNameMeaning(heap s)pre parent->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"rom_put"[start;count]s=Ok(putValues,written)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram internFuel)"intern_nstr"[pre;poolTop(heap s);count](setLocs written[5%nat]putValues)=Ok(returned,final)->
 exists value names',returned=[value]/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 FrontNameMeaning(heap final)value(Syntax.NStr parent(romNameBytes(bytes(heap s)244)start count)).
Proof.
 intros Before Parent Put Intern.
 pose proof Before as[[Shared Pool NB LB UB Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct(checker_rom_put_source names levels lists graph persistent scratch putFuel s start count putValues written handles nameHandles levelHandles st Before Put)
 as[PutValues[PutLocals[Written[Frame Top]]]].
 pose proof Written as[[SharedAfter PoolAfter NBAfter LBAfter UBAfter ListsAfter ObservedAfter StoresAfter ConstsAfter ExprsAfter LevelsAfter NamesAfter]LiteralsAfter].
 assert(ParentAfter:FrontNameMeaning(heap written)pre parent).
 { exact(front_name_meaning_extend names names(heap s)(heap written)pre parent(state_names _ _ _ Shared)(state_names _ _ _ SharedAfter)(fun _ _ H=>H)Parent). }
 assert(Prepared:heap(setLocs written[5%nat]putValues)=heap written)by apply setLocs_heap.
 assert(PreparedState:TenSourceState names levels lists graph persistent scratch(heap(setLocs written[5%nat]putValues))handles nameHandles levelHandles st)by(rewrite Prepared;exact Written).
 assert(PreparedParent:FrontNameMeaning(heap(setLocs written[5%nat]putValues))pre parent)by(rewrite Prepared;exact ParentAfter).
 assert(Range:U(poolTop(heap s))+U count<=U(poolTop(heap(setLocs written[5%nat]putValues))))by(rewrite Prepared,Top;lia).
 destruct(checker_reserved_name_string names levels lists graph persistent scratch internFuel(setLocs written[5%nat]putValues)pre(poolTop(heap s))count returned final handles nameHandles levelHandles st parent PreparedState PreparedParent Range Intern)
 as[Locals[value[names'[Values[Views[After Meaning]]]]]].
 exists value,names';split;[exact Values|split;[exact Views|split;[exact After|]]].
 rewrite Prepared in Meaning.
 destruct(checker_rom_put_name_bytes putFuel s start count putValues written Pool Put)as[_[_ Bytes]].
 rewrite Bytes in Meaning;exact Meaning.
Qed.
Print Assumptions checker_rom_name_string_branch.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNameStringBranch.v').write_text(TEXT)
 print('Generated exact original ROM-copy/string-intern name branch composition.')
if __name__=='__main__':main()
