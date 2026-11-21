#!/usr/bin/env python3
"""Bind both complete literal interners to the exact pinned checker source."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode
 AguaLArenaLiteralKindFindInvoke AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindLogical AguaLArenaLiteralRawFindLogical
 AguaLArenaUniverseListInternCode AguaLArenaLiteralInternModel AguaLArenaLiteralInternInvoke
 AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerFrontNatLiteralRead AguaCheckerFrontLiteralPush @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode
 AguaLArenaLiteralKindFindInvoke AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindLogical AguaLArenaLiteralRawFindLogical
 AguaLArenaUniverseListInternCode AguaLArenaLiteralInternModel AguaLArenaLiteralInternInvoke.
Open Scope string_scope.
Unset Implicit Arguments.
'''
TAIL=r'''Definition literalSourceFind(stringKind:bool):=if stringKind then "lit_find_str" else "lit_find".
Definition literalSourceMatch(stringKind:bool):=if stringKind then "lit_match_str" else "lit_match".
Definition literalSourceIntern(stringKind:bool):=if stringKind then "intern_lit_str" else "intern_lit".
Local Opaque AguaCheckerSourceProgram exec invoke U W literalInternModel.
Theorem checker_literal_find_execution stringKind fuel s t o l hash values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourceFind stringKind)[t;o;l;hash]s=Ok(values,final)->
 values=literalKindFindProbe(literalSourceKind stringKind)(heap s)t o l hash /\final=s /\values<>[].
Proof.
 apply literal_kind_find_invoke with(matchName:=literalSourceMatch stringKind)(eqName:="limbs_eq");
 [exact checker_limbs_eq_lookup|destruct stringKind;[exact checker_lit_match_str_lookup|exact checker_lit_match_lookup]|
 destruct stringKind;[exact checker_lit_find_str_lookup|exact checker_lit_find_lookup]].
Qed.
Theorem checker_literal_intern_storage stringKind fuel s o l on persistent scratch values final:
 LiteralRawStore(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourceIntern stringKind)[o;l]s=Ok(values,final)->
 locals final=locals s /\exists value,values=[value] /\
 let '(h,persistent',scratch'):=literalInternModel(literalSourceKind stringKind,poolWords(heap s)o l)(W 0)on persistent scratch in
 decode value=h /\LiteralRawStore(heap final)on persistent' scratch'.
Proof.
 intro Store;apply literal_intern_invoke with(hashName:="lit_hash")(findName:=literalSourceFind stringKind)
 (matchName:=literalSourceMatch stringKind)(eqName:="limbs_eq")(pushName:=literalSourcePush stringKind)(pb:=W 536870912)(sb:=W 2684354560);
 [split;reflexivity|exact Store|exact checker_lit_hash_lookup|exact checker_limbs_eq_lookup|
 destruct stringKind;[exact checker_lit_match_str_lookup|exact checker_lit_match_lookup]|
 destruct stringKind;[exact checker_lit_find_str_lookup|exact checker_lit_find_lookup]|
 destruct stringKind;[exact checker_lit_push_str_lookup|exact checker_lit_push_lookup]|
 destruct stringKind;[exact checker_intern_lit_str_lookup|exact checker_intern_lit_lookup]].
Qed.
Print Assumptions checker_literal_find_execution.
Print Assumptions checker_literal_intern_storage.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,fs=read_program(source);indices={n:next(i for i,f in enumerate(fs)if f[0]==n)for n in ['lit_find_str','intern_lit','intern_lit_str']}
 text=HEADER.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({j//32 for j in indices.values()})))
 for name,i in indices.items():
  suffix='_str'if name.endswith('_str')else''
  body='exactLiteralFind "lit_match_str"'if name=='lit_find_str'else f'exactUniverseListIntern "lit_hash" "lit_find{suffix}" "lit_push{suffix}"(W 536870912)(W 2684354560)'
  text+=f'Theorem checker_{name}_definition:AguaCheckerSourceFn{i:04d}={body}.\nProof. vm_compute;reflexivity. Qed.\n'
  text+=f'Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({body}).\nProof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.\n'
  text+=f'Print Assumptions checker_{name}_definition.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralIntern.v').write_text(text+TAIL)
 print('Generated exact original natural/string literal interner identities and complete two-tier store refinement.')
if __name__=='__main__':main()
