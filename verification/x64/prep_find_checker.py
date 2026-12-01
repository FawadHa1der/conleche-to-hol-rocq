#!/usr/bin/env python3
"""Expose first-unused-match selection from the actual original preparation search."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='prep_find')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepFind AguaLPrepFindFirst
 AguaCheckerDeclDeclares AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepFind AguaLPrepFindFirst.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_prep_find_definition:AguaCheckerSourceFn{index:04d}=exactPrepFind "prep_find" "decl_declares".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prep_find_lookup:lookup AguaCheckerSourceProgram "prep_find"=Some(exactPrepFind "prep_find" "decl_declares").
Proof. rewrite <-checker_prep_find_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W prepFindResult.
Theorem checker_prep_find fuel s used count key index values final:
 U index<=U count->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_find"[used;count;key;index]s=Ok(values,final)->
 final=s/\\
 ((values=[W 0]/\\forall candidate,U index<=U candidate<U count->prepCandidate(heap s)used key candidate=false)\\/
 exists chosen,values=[add chosen(W 1)]/\\add chosen(W 1)<>W 0/\\
 U index<=U chosen<U count/\\prepCandidate(heap s)used key chosen=true/\\
 forall candidate,U index<=U candidate<U chosen->prepCandidate(heap s)used key candidate=false).
Proof.
 intros Index Run.
 destruct(prep_find_execution AguaCheckerSourceProgram fuel "prep_find" "decl_declares" "decl_declares_go" used count key index s values final
 checker_prep_find_lookup checker_decl_declares_lookup checker_decl_declares_rows_lookup Run)as[Values Final].
 assert(Count:U index+Z.of_nat(Z.to_nat(U count-U index))=U count)by(rewrite Z2Nat.id by lia;lia).
 assert(Small:U index+Z.of_nat(Z.to_nat(U count-U index))<wordModulus)by(rewrite Count;exact(proj2(U_range count))).
 split;[exact Final|].
 destruct(prep_find_first(Z.to_nat(U count-U index))(heap s)used key index Small)as[[Missing None]|(chosen & Found & Range & Match & First)].
 - left;rewrite Missing in Values;rewrite Count in None;split;assumption.
 - right;exists chosen;rewrite Found in Values;split;[exact Values|split].
   + exact(prep_found_nonzero(Z.to_nat(U count-U index))index chosen Small Range).
   + rewrite Count in Range;exact(conj Range(conj Match First)).
Qed.
Print Assumptions checker_prep_find.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepFind.v').write_text(text)
 print('Generated original preparation first-match search, miss result and read-only frame.')
if __name__=='__main__':main()
