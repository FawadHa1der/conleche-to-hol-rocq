#!/usr/bin/env python3
"""Bind the actual ls_match source function to collision-safe physical list equality."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPoolHash AguaLArenaPoolReadback
 AguaLArenaUniverseListMatchCode AguaLArenaUniverseListMatch AguaLArenaUniverseListRecord
 AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerSourcePart@PART@.
Import ListNotations X64Words AguaL AguaLArenaPoolHash AguaLArenaPoolReadback
 AguaLArenaUniverseListMatchCode AguaLArenaUniverseListMatch AguaLArenaUniverseListRecord.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_ls_match_definition:AguaCheckerSourceFn@INDEX@=exactUniverseListMatch "limbs_eq".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_ls_match_lookup:lookup AguaCheckerSourceProgram "ls_match"=Some(exactUniverseListMatch "limbs_eq").
Proof. rewrite <-checker_ls_match_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_ls_match_execution fuel s t i o l h values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_match"[t;i;o;l;h]s=Ok(values,final)->
 values=[if universeListMatchValue(heap s)t i o l h then W 1 else W 0] /\final=s.
Proof. apply universe_list_match_invoke with(eqName:="limbs_eq");[exact checker_limbs_eq_lookup|exact checker_ls_match_lookup]. Qed.
Theorem checker_ls_match_words fuel s t i o l key values final:
 UniverseListConsRecord(heap s)t i key->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_match"[t;i;o;l;poolHash(heap s)o l]s=Ok(values,final)->
 final=s /\(values=[W 1]<->key=poolWords(heap s)o l).
Proof.
 intros Record Run;destruct(checker_ls_match_execution fuel s t i o l(poolHash(heap s)o l)values final Run)as[Values Final].
 split;[exact Final|];rewrite Values,<-universe_list_hash_slice,<- (universe_list_record_match _ _ _ _ _ _ Record).
 destruct(universeListMatchValue(heap s)t i o l(universeListHash(poolWords(heap s)o l)));split;intro E;try reflexivity;discriminate.
Qed.
Print Assumptions checker_ls_match_definition.
Print Assumptions checker_ls_match_words.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='ls_match')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontUniverseListMatch.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated exact pinned ls_match and physical word equality semantics.')
if __name__=='__main__':main()
