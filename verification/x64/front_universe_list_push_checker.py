#!/usr/bin/env python3
"""Bind the entire pinned ls_push source to its real metadata scan and append/growth body."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
 AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadModel AguaLArenaUniverseListReadLoop AguaLArenaUniverseListPushCode
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerSourcePart@PART@.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
 AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadModel AguaLArenaUniverseListReadLoop AguaLArenaUniverseListPushCode.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_ls_push_definition:AguaCheckerSourceFn@INDEX@=completeUniverseListPush AguaCheckerSourceData0000.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_ls_push_lookup:lookup AguaCheckerSourceProgram "ls_push"=Some(completeUniverseListPush AguaCheckerSourceData0000).
Proof. rewrite <-checker_ls_push_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec U W.
Theorem checker_ls_push_read fuel s r final:
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(body AguaCheckerSourceFn@INDEX@)s=Ok(r,final)->
 exists mid,heap mid=heap s /\locals mid 7=universeListParam AguaCheckerSourceData0000(heap s)(locals s 1)(locals s 2) /\
 (forall j,(j<7)%nat->locals mid j=locals s j) /\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
 (universeListPushBody(mapS(lvF 13)(growCode 40 Fingerprint)))mid=Ok(r,final).
Proof. rewrite checker_ls_push_definition;apply universe_list_read_then. Qed.
Print Assumptions checker_ls_push_definition.
Print Assumptions checker_ls_push_read.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='ls_push')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontUniverseListPush.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated exact complete ls_push source and real metadata scan correspondence.')
if __name__=='__main__':main()
