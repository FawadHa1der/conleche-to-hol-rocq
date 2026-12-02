#!/usr/bin/env python3
"""Identify an actual physical-word note with one exact ordered fold step."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLHoistMemoRelation AguaLHoistNote AguaLHoistNotesFold
 AguaCheckerHoistNote AguaCheckerHoistIndexGet AguaCheckerHoistMemoFind AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLHoistMemoRelation AguaLHoistNote AguaLHoistNotesFold.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_note_fold fuel s key index current target stack count table values final:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->key<>tombstone->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_note"[key;index;current;target;stack;count]s=Ok(values,final)->
 values=[fst(notes table index current target stack[key]count(heap s))]/\
 heap final=snd(notes table index current target stack[key]count(heap s))/\locals final=locals s.
Proof.
 intros Relation Allowed Call.
 destruct(AguaLHoistNote.execution AguaCheckerSourceProgram fuel "hoist_note"(MemoSchema 76(W 75))"hoist_ix" "hn_find"
 s key index current target stack count values final table checker_hoist_note_lookup checker_hoist_ix_lookup checker_hn_find_lookup
 Relation Allowed Call)as[Values Final].
 subst final;cbn[notes fst snd heap locals];exact(conj Values(conj eq_refl eq_refl)).
Qed.
Print Assumptions checker_hoist_note_fold.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistNoteFold.v').write_text(TEXT)
 print('Generated exact single physical-word note/counter/memory fold correspondence.')
if __name__=='__main__':main()
