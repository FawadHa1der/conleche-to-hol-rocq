#!/usr/bin/env python3
"""Bind original intern_ls and ls_push calls to complete collision-safe stores and computed metadata."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListPushInvoke AguaLArenaUniverseListInternCode
 AguaLArenaUniverseListInternModel AguaLArenaUniverseListInternInvoke
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerStringRead AguaCheckerFrontUniverseListMatch
 AguaCheckerFrontUniverseListFind AguaCheckerFrontUniverseListPush AguaCheckerSourcePart@PART@.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListPushInvoke AguaLArenaUniverseListInternCode
 AguaLArenaUniverseListInternModel AguaLArenaUniverseListInternInvoke.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_intern_ls_definition:AguaCheckerSourceFn@INDEX@=exactUniverseListIntern "lit_hash" "ls_find" "ls_push"(W 0)(W 2147483648).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_intern_ls_lookup:lookup AguaCheckerSourceProgram "intern_ls"=Some(exactUniverseListIntern "lit_hash" "ls_find" "ls_push"(W 0)(W 2147483648)).
Proof. rewrite <-checker_intern_ls_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W universeListInternModel.
Theorem checker_ls_push_persistent fuel s o l hash j d values final persistent scratch:
 UniverseListColumns(heap s)false persistent scratch->hash=universeListHash(poolWords(heap s)o l)->
 universeListProbe(heap s)(W 0)o l=[W 0;W 0;j;d]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_push"[W 0;o;l;hash;j]s=Ok(values,final)->
 values=[count(constructorSchema CLevels)(heap s)(W 0)] /\locals final=locals s /\
 UniverseListColumns(heap final)false
 (push universeListEq persistent(poolWords(heap s)o l)(universeListParam AguaCheckerSourceData0000(heap s)o l)
  (decode(makeHandle(constructorSchema CLevels)(W 0)(count(constructorSchema CLevels)(heap s)(W 0)))))scratch.
Proof. intros Store Hash Probe;apply universe_list_push_persistent with(d:=d);[exact Store|exact Hash|exact Probe|exact checker_ls_push_lookup]. Qed.
Theorem checker_ls_push_scratch fuel s o l hash j d values final on persistent scratch:
 UniverseListColumns(heap s)on persistent scratch->hash=universeListHash(poolWords(heap s)o l)->
 universeListProbe(heap s)(W 1)o l=[W 0;W 0;j;d]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_push"[W 1;o;l;hash;j]s=Ok(values,final)->
 values=[count(constructorSchema CLevels)(heap s)(W 1)] /\locals final=locals s /\
 UniverseListColumns(heap final)on persistent
 (push universeListEq scratch(poolWords(heap s)o l)(universeListParam AguaCheckerSourceData0000(heap s)o l)
  (decode(makeHandle(constructorSchema CLevels)(W 1)(count(constructorSchema CLevels)(heap s)(W 1))))).
Proof. intros Store Hash Probe;apply universe_list_push_scratch with(d:=d);[exact Store|exact Hash|exact Probe|exact checker_ls_push_lookup]. Qed.
Theorem checker_intern_ls_storage fuel s o l on persistent scratch values final:
 UniverseListColumns(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[o;l]s=Ok(values,final)->locals final=locals s /\
 exists value,values=[value] /\
 let '(h,persistent',scratch'):=universeListInternModel(poolWords(heap s)o l)(universeListParam AguaCheckerSourceData0000(heap s)o l)on persistent scratch in
 decode value=h /\UniverseListColumns(heap final)on persistent' scratch'.
Proof.
 intro Store;apply universe_list_intern_invoke with(hashName:="lit_hash")(findName:="ls_find")(matchName:="ls_match")(eqName:="limbs_eq")(pushName:="ls_push")(pb:=W 0)(sb:=W 2147483648);
 [split;reflexivity|exact Store|exact checker_lit_hash_lookup|exact checker_limbs_eq_lookup|exact checker_ls_match_lookup|
 exact checker_ls_find_lookup|exact checker_ls_push_lookup|exact checker_intern_ls_lookup].
Qed.
Print Assumptions checker_intern_ls_definition.
Print Assumptions checker_ls_push_persistent.
Print Assumptions checker_ls_push_scratch.
Print Assumptions checker_intern_ls_storage.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='intern_ls')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontUniverseListIntern.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated exact original intern_ls and full logical store/metadata refinement.')
if __name__=='__main__':main()
