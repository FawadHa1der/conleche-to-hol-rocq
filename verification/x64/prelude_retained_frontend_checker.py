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

From ConLeche Require Import AguaLFrontInputList AguaLInputView AguaLInputFrontendFrame AguaLInputDeclarationFrame AguaLFrontAllFileInput AguaLFrontAllFileRecord
 SourcePreludeBytes SourcePreludeParse AguaLFrontPreludeRecords AguaLFrontPreludeReconstruction
 AguaCheckerSourceData AguaCheckerPreludeSourceBytes AguaCheckerPreludeInputExecution AguaCheckerFrontRetainedFuel AguaCheckerByteFrame.
Import AguaLFrontInputList AguaLInputView AguaLInputFrontendFrame AguaLInputDeclarationFrame AguaLFrontAllFileInput AguaLFrontAllFileRecord
 AguaLFrontPreludeRecords AguaLFrontPreludeReconstruction.
Theorem checker_prelude_input_size:Z.of_nat(List.length AguaCheckerSourceData0010)+4<wordModulus.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceData0010 SourcePreludeBytes.bytes SourcePreludeParse.state preludeRecords.
Theorem checker_prelude_retained_frontend names levels lists graph persistent scratch fuel s returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState StateD_init)->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)[]->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pre_front_run"[]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw,
 Utf8State raw SourcePreludeParse.state/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw)/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 List.length(st_decls raw)=11%nat/\(forall array,AguaL.bytes(heap final)array=AguaL.bytes(heap s)array).
Proof.
 intros Before Ready Arena Flag Small70 Small71 Run.
 pose proof(checker_prelude_frontend_execution fuel[]s returned final Run)as Projected.
 assert(Initial:TenSourceState names levels lists graph persistent scratch(inputMemory 243 AguaCheckerSourceData0010(heap s))[][][](clearedSourceState StateD_init)).
 { exact(proj2(input_ten_source 243 AguaCheckerSourceData0010 names levels lists graph persistent scratch(heap s)[][][](clearedSourceState StateD_init))Before). }
 assert(InitialArena:FullDeclarationArena levels(inputMemory 243 AguaCheckerSourceData0010(heap s))(st_decls StateD_init)).
 { exact(proj2(input_full_declaration_arena 243 AguaCheckerSourceData0010 levels(heap s)[]Ready)Arena). }
 assert(Size:Z.of_nat(List.length(AguaL.bytes(inputMemory 243 AguaCheckerSourceData0010(heap s))243))+4<wordModulus).
 { rewrite input_bytes_same;exact checker_prelude_input_size. }
 assert(Parsed:AllFileInputLines(frontInput(inputMemory 243 AguaCheckerSourceData0010(heap s)))0 preludeRecords).
 { rewrite checker_prelude_source_input;exact prelude_records_input. }
 destruct(checker_front_retained_any_fuel names levels lists graph persistent scratch StateD_init StateD_init preludeRecords fuel
 (inputState 243 AguaCheckerSourceData0010 s)returned(inputState 243 AguaCheckerSourceData0010 final)
 Initial utf8_state_init Ready InitialArena Flag Small70 Small71 Size Parsed Projected)
 as[Returned[Locals[names'[levels'[lists'[graph'[persistent'[scratch'[handles'[nameHandles'[levelHandles'[raw[rich[Fold[Utf8[After[ReadyAfter[ArenaAfter[FlagAfter[Small70After[Small71After Bytes]]]]]]]]]]]]]]]]]]]]].
 change(applyAllFileLines StateD_init preludeRecords=inr rich)in Fold.
 rewrite prelude_records_reconstructed in Fold;injection Fold as Same;subst rich.
 split;[exact Returned|split;[exact Locals|]].
 exists names',levels',lists',graph',persistent',scratch',handles',nameHandles',levelHandles',raw.
 split;[exact Utf8|split].
 - exact(proj1(input_ten_source 243 AguaCheckerSourceData0010 names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw)After).
 - split;[exact ReadyAfter|split].
   + exact(proj1(input_full_declaration_arena 243 AguaCheckerSourceData0010 levels'(heap final)(st_decls raw)ReadyAfter)ArenaAfter).
   + split;[exact FlagAfter|split;[exact Small70After|split;[exact Small71After|split]]].
     * rewrite(Forall2_length(utf8_decls _ _ Utf8));exact SourcePreludeParse.eleven_declarations.
     * intro array;exact(@checker_source_byte_frame fuel "pre_front_run"[]s returned final Run array).
Qed.
Print Assumptions checker_prelude_retained_frontend.

'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPreludeRetainedFrontend.v').write_text(TEXT)
 print('Generated original retained frontend execution theorem.')
if __name__=='__main__':main()
