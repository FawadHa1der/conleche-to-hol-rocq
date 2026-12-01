#!/usr/bin/env python3
"""Bind the complete ROM copy/resource proof to the exact original checker."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);idx=next(i for i,f in enumerate(functions)if f[0]=='rom_put')
 text=fr'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontStringWriteFrame
 AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode
 AguaLRomPutCode AguaLRomPutState AguaCheckerSourceData AguaCheckerSourceProgram AguaCheckerSourcePart{idx//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontStringWriteFrame
 AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLRomPutCode AguaLRomPutState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_rom_put_definition:AguaCheckerSourceFn{idx:04d}=exactRomPut AguaCheckerSourceData0007.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_rom_put_lookup:lookup AguaCheckerSourceProgram "rom_put"=Some(exactRomPut AguaCheckerSourceData0007).
Proof. rewrite <-checker_rom_put_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke AguaCheckerSourceData0007.
Theorem checker_rom_put_source names levels lists graph persistent scratch fuel s start count values final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_put"[start;count]s=Ok(values,final)->
 values=[poolTop(heap s)]/\locals final=locals s/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 StringWriteFrame(heap s)(heap final)/\U(poolTop(heap final))=U(poolTop(heap s))+U count.
Proof.
 intros Before Run;exact(rom_put_state names levels lists graph persistent scratch AguaCheckerSourceProgram "rom_put" AguaCheckerSourceData0007 fuel s start count values final handles nameHandles levelHandles st Before checker_rom_put_lookup Run).
Qed.
Theorem checker_rom_put_resources names levels lists graph persistent scratch fuel s start count values final handles nameHandles levelHandles st declarations:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)declarations->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_put"[start;count]s=Ok(values,final)->
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)declarations/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 (forall array,bytes(heap final)array=bytes(heap s)array).
Proof.
 intros Before Ready Arena Flag Small70 Small71 Run.
 exact(rom_put_resources names levels lists graph persistent scratch AguaCheckerSourceProgram "rom_put" AguaCheckerSourceData0007 fuel s start count values final handles nameHandles levelHandles st declarations Before Ready Arena Flag Small70 Small71 checker_rom_put_lookup Run).
Qed.
Print Assumptions checker_rom_put_source.
Print Assumptions checker_rom_put_resources.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomPutSource.v').write_text(text)
 print('Generated exact original ROM copy/frontend resource connection.')
if __name__=='__main__':main()
