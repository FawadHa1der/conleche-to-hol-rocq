#!/usr/bin/env python3
"""Bind the pinned ls_find body to the complete collision-safe list table lookup."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation
 AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindReady AguaLArenaUniverseListFindInvoke AguaLArenaUniverseListFindLogical
 AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerFrontUniverseListMatch AguaCheckerSourcePart@PART@.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation
 AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindReady AguaLArenaUniverseListFindInvoke AguaLArenaUniverseListFindLogical.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_ls_find_definition:AguaCheckerSourceFn@INDEX@=exactUniverseListFind "ls_match".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_ls_find_lookup:lookup AguaCheckerSourceProgram "ls_find"=Some(exactUniverseListFind "ls_match").
Proof. rewrite <-checker_ls_find_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_ls_find_execution fuel s t o l h values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_find"[t;o;l;h]s=Ok(values,final)->
 values=universeListFindProbe(heap s)t o l h /\final=s /\values<>[].
Proof. apply universe_list_find_invoke with(matchName:="ls_match")(eqName:="limbs_eq");
 [exact checker_limbs_eq_lookup|exact checker_ls_match_lookup|exact checker_ls_find_lookup]. Qed.
Theorem checker_ls_find_logical fuel s t rows o l values final:
 UniverseListTier(heap s)t rows->TierLayout(constructorSchema CLevels)(heap s)t->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_find"[t;o;l;universeListHash(poolWords(heap s)o l)]s=Ok(values,final)->
 final=s /\UniverseListFindResult t rows(poolWords(heap s)o l)values.
Proof. apply universe_list_find_correct with(matchName:="ls_match")(eqName:="limbs_eq");
 [exact checker_limbs_eq_lookup|exact checker_ls_match_lookup|exact checker_ls_find_lookup]. Qed.
Print Assumptions checker_ls_find_definition.
Print Assumptions checker_ls_find_logical.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='ls_find')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontUniverseListFind.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated exact pinned ls_find and collision-safe logical lookup.')
if __name__=='__main__':main()
