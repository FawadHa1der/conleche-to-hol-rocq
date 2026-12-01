#!/usr/bin/env python3
"""Discharge the exact declaration-key anonymous fallback using the checked real interner."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='decl_key')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLFrontTenSourceState AguaLDeclKey
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d} AguaCheckerReservedNameAnon.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLFrontTenSourceState AguaLDeclKey.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_decl_key_definition:AguaCheckerSourceFn{index:04d}=exactDeclKey "intern_nanon".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_key_lookup:lookup AguaCheckerSourceProgram "decl_key"=Some(exactDeclKey "intern_nanon").
Proof. rewrite <-checker_decl_key_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke declKeyRead.
Theorem checker_decl_key names levels lists graph persistent scratch fuel s index values final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_key"[index]s=Ok(values,final)->
 exists key names',values=[key]/\\NameViewsExtend names names'/\\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\\
 match declKeyRead(heap s)index with
 |Some direct=>key=direct/\\final=s
 |None=>FrontNameMeaning(heap final)key Syntax.NAnon
 end.
Proof.
 intros Before Run.
 pose proof(decl_key_execution AguaCheckerSourceProgram fuel "decl_key" "intern_nanon" index s values final checker_decl_key_lookup Run)as Key.
 destruct(declKeyRead(heap s)index)as[direct|]eqn:Read.
 - destruct Key as[Values Final];subst values final;exists direct,names;split;[reflexivity|split;[intros h node Found;exact Found|split;[exact Before|split;reflexivity]]].
 - destruct Key as(k & before & returned & after & Fuel & Heap & Call & Values & Final).
   destruct(checker_reserved_name_anon names levels lists graph persistent scratch k before returned after handles nameHandles levelHandles raw
     ltac:(rewrite Heap;exact Before)Call)as[Locals(key & names' & Returned & Views & After & Meaning)].
   rewrite Returned in Values;cbn[hd]in Values;subst values;rewrite Final;cbn[heap].
   exists key,names';exact(conj eq_refl(conj Views(conj After Meaning))).
Qed.
Print Assumptions checker_decl_key.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerDeclKey.v').write_text(text)
 print('Generated actual declaration-key calls with complete anonymous fallback and frontend retention.')
if __name__=='__main__':main()
