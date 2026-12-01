#!/usr/bin/env python3
"""Bind original name lookup and first-position insertion to complete memo semantics."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 for name,kind in [('hoist_ix','Get'),('hoist_ins','Insert')]:
  index=next(i for i,f in enumerate(functions)if f[0]==name)
  exact='exactHoistIx 76 "hn_find"'if kind=='Get'else'exactHoistIns "hn_find" "hn_put"'
  text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLHoistMemoRelation AguaLHoistIndex{kind} AguaLHoistFrame AguaCheckerHoistMemoFind AguaCheckerHoistMemoPut
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLHoistMemoRelation AguaLHoistIndex{kind} AguaLHoistFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_{name}_definition:AguaCheckerSourceFn{index:04d}={exact}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({exact}).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
'''
  if kind=='Get':text+=r'''Theorem checker_hoist_ix_source fuel s key values final table:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->key<>tombstone->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_ix"[key]s=Ok(values,final)->
 values=[indexResult table key]/\final=s.
Proof.
 intros Relation Allowed Run;exact(AguaLHoistIndexGet.execution AguaCheckerSourceProgram fuel "hoist_ix"(MemoSchema 76(W 75))"hn_find"
 s key values final table checker_hoist_ix_lookup checker_hn_find_lookup Relation Allowed Run).
Qed.
Print Assumptions checker_hoist_ix_source.
'''
  else:text+=r'''Theorem checker_hoist_ins_source fuel s key position values final table:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->key<>tombstone->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_ins"[key;position]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap final)(insertFirst table key(add position(W 1)))/\HoistFrame(heap s)(heap final).
Proof.
 intros Relation Allowed Run;apply(AguaLHoistIndexInsert.execution AguaCheckerSourceProgram fuel "hoist_ins"(MemoSchema 76(W 75))"hn_find" "hn_put"
 s key position values final table checker_hoist_ins_lookup checker_hn_find_lookup checker_hn_put_lookup).
 - cbn[memoArray];lia.
 - vm_compute;intuition discriminate.
 - discriminate.
 - exact Relation.
 - exact Allowed.
 - exact Run.
Qed.
Print Assumptions checker_hoist_ins_source.
'''
  a.output.mkdir(parents=True,exist_ok=True);(a.output/f'AguaCheckerHoistIndex{kind}.v').write_text(text)
 print('Generated original hoist_ix and first-binding-preserving hoist_ins source contracts.')
if __name__=='__main__':main()
