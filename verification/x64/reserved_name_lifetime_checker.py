#!/usr/bin/env python3
"""Compose name graph extension with real reserved-call frames to retain complete old rows."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension
 AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed AguaLFrontInductiveWorkCode
 AguaCheckerSourceProgram AguaCheckerReservedFrontendFrames.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension
 AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed AguaLFrontInductiveWorkCode.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_reserved_name_lifetime names names' levels lists graph persistent scratch name fuel args s returned final handles nameHandles levelHandles st declarations:
 In name checkerReservedNames->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st->
 NameViewsExtend names names'->ParamReady(heap s)->FullDeclarationArena levels(heap s)declarations->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)declarations/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 (forall array,bytes(heap final)array=bytes(heap s)array).
Proof.
 intros Member Before After Views Ready Arena Flag Small70 Small71 Run.
 destruct(checker_reserved_frame name fuel args s returned final Member Run)as[Rows[Params[Control Bytes]]].
 destruct(checker_reserved_resources name fuel args s returned final Member Ready Small70 Small71 Run)as[ReadyAfter[Small70After Small71After]].
 split;[exact ReadyAfter|split].
 - eapply(full_declaration_mixed_arena names names' levels levels lists lists graph graph persistent persistent scratch scratch
 (heap s)(heap final)handles handles nameHandles nameHandles levelHandles levelHandles st st declarations);
 try exact Before;try exact After;try exact Views;try exact Rows;try exact Params;try exact Ready;try exact Arena;
 cbv[LevelViewsExtend UniverseListViewsExtend ExprViewsExtend];intros;assumption.
 - split;[rewrite Control;exact Flag|exact(conj Small70After(conj Small71After Bytes))].
Qed.
Print Assumptions checker_reserved_name_lifetime.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedNameLifetime.v').write_text(TEXT)
 print('Generated original reserved-name complete row and resource lifetime composition.')
if __name__=='__main__':main()
