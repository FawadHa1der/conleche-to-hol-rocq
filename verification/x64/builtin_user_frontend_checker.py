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

From ConLeche Require Import SourcePreludeParse AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
 AguaCheckerBuiltinPreludeSource AguaCheckerFrontRetainedFuel.
Import AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord.
Local Opaque SourcePreludeParse.state U W.
Theorem checker_builtin_user_frontend names levels lists graph persistent scratch records preludeFuel userFuel s preludeValues ready values final:
 TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState StateD_init)->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)[]->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->AllFileInputLines(frontInput(heap s))0 records->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram preludeFuel)"builtin_prelude"[]s=Ok(preludeValues,ready)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram userFuel)"front_run"[]ready=Ok(values,final)->
 preludeValues=[W 0]/\values=[W 0]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw user,
 applyAllFileLines StateD_init records=inr user/\
 Utf8State raw(prependDeclarations(st_decls SourcePreludeParse.state)user)/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw)/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Before Ready Arena Flag Small70 Small71 Size Parsed Prelude User.
 destruct(checker_builtin_prelude_source names levels lists graph persistent scratch preludeFuel s preludeValues ready
 Before Ready Arena Flag Small70 Small71 Prelude)
 as(PreludeValues & PreludeLocals & pnames & plevels & plists & pgraph & ppersistent & pscratch & praw & PUtf8 & PState & PReady & PArena & PFlag & PSmall70 & PSmall71 & Eleven & Count & PBytes).
 assert(PSize:Z.of_nat(List.length(AguaL.bytes(heap ready)243))+4<wordModulus).
 { rewrite(PBytes 243%nat);exact Size. }
 assert(PParsed:AllFileInputLines(frontInput(heap ready))0 records).
 { unfold frontInput;rewrite(PBytes 243%nat);exact Parsed. }
 destruct(checker_front_retained_any_fuel pnames plevels plists pgraph ppersistent pscratch praw SourcePreludeParse.state records userFuel ready values final
 PState PUtf8 PReady PArena PFlag PSmall70 PSmall71 PSize PParsed User)
 as[Values[Locals[names'[levels'[lists'[graph'[persistent'[scratch'[handles'[nameHandles'[levelHandles'[raw[rich[Fold[Utf8[After[ReadyAfter[ArenaAfter[FlagAfter[Small70After[Small71After Bytes]]]]]]]]]]]]]]]]]]]]].
 unfold resetSourceDeclarations in Fold;rewrite prepend_apply_lines in Fold.
 destruct(applyAllFileLines StateD_init records)as[error|user]eqn:UserFold;cbn[prependResult]in Fold;[discriminate|].
 injection Fold as Same;subst rich.
 split;[exact PreludeValues|split;[exact Values|split;[rewrite Locals;exact PreludeLocals|]]].
 exists names',levels',lists',graph',persistent',scratch',handles',nameHandles',levelHandles',raw,user.
 split;[reflexivity|split;[exact Utf8|split;[exact After|split;[exact ReadyAfter|split;[exact ArenaAfter|split;[exact FlagAfter|split;[exact Small70After|split;[exact Small71After|]]]]]]]].
 rewrite Bytes;exact(PBytes 243%nat).
Qed.
Print Assumptions checker_builtin_user_frontend.

'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerBuiltinUserFrontend.v').write_text(TEXT)
 print('Generated original retained frontend execution theorem.')
if __name__=='__main__':main()
