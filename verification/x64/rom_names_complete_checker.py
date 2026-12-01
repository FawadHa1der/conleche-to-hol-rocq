#!/usr/bin/env python3
"""Compose the complete original name-vector traversal with all retained frontend resources."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLArenaMemory
 AguaLArenaNameGraphExtension AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLRomNamesModel
 AguaCheckerSourceProgram AguaCheckerRomNamesSource AguaCheckerReservedFrontendFrames AguaCheckerReservedNameLifetime.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLRomNamesModel.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_rom_names_complete fuel names levels lists graph persistent scratch s start count base values final handles nameHandles levelHandles st declarations:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)declarations->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_names_to"[start;count;base]s=Ok(values,final)->
 locals final=locals s/\exists names' decoded next,
 values=[next]/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 romNamesDecode fuel(bytes(heap s)244)start count=Some(decoded,next)/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)declarations/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 (forall array,bytes(heap final)array=bytes(heap s)array).
Proof.
 intros Before Ready Arena Flag Small70 Small71 Run.
 destruct(checker_rom_names_source fuel names levels lists graph persistent scratch s start count base values final handles nameHandles levelHandles st Before Run)
 as[names'[decoded[next[Values[Views[After Decode]]]]]].
 pose proof(checker_reserved_name_lifetime names names' levels lists graph persistent scratch "rom_names_to" fuel[start;count;base]s values final
 handles nameHandles levelHandles st declarations checker_reserved_rom_names_to_member Before After Views Ready Arena Flag Small70 Small71 Run)as Resources.
 split;[exact(@invoke_locals _ _ _ _ _ _ _ Run)|exists names',decoded,next].
 exact(conj Values(conj Views(conj After(conj Decode Resources)))).
Qed.
Print Assumptions checker_rom_names_complete.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNamesComplete.v').write_text(TEXT)
 print('Generated complete original reserved-name traversal and retained physical resources.')
if __name__=='__main__':main()
