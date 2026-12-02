#!/usr/bin/env python3
"""Bind the actual dependency note to its preserved expression-visited memo."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistNote AguaLHoistNoteFrame
 AguaCheckerHoistNote AguaCheckerHoistIndexGet AguaCheckerHoistMemoFind AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistNote.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_note_seen fuel s key index current target stack count table nameTable values final:
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)nameTable->key<>tombstone->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_note"[key;index;current;target;stack;count]s=Ok(values,final)->
 HoistSparseRelation(MemoSchema 75(W 73))(heap final)table/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap final)nameTable/\HoistFrame(heap s)(heap final)/\exists returned,values=[returned].
Proof.
 intros Seen Names Allowed Run.
 destruct(AguaLHoistNote.execution AguaCheckerSourceProgram fuel "hoist_note"(MemoSchema 76(W 75))"hoist_ix" "hn_find"
 s key index current target stack count values final nameTable checker_hoist_note_lookup checker_hoist_ix_lookup checker_hn_find_lookup
 Names Allowed Run)as[Values Final];subst final;cbn[heap].
 split;[apply AguaLHoistNoteFrame.sparse;[discriminate|exact Seen]|split].
 - apply AguaLHoistNoteFrame.sparse;[discriminate|exact Names].
 - split;[apply AguaLHoistNoteFrame.frame|eexists;exact Values].
Qed.
Print Assumptions checker_hoist_note_seen.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistNoteSeen.v').write_text(TEXT)
 print('Generated actual note preservation of visited/name memos and source frame.')
if __name__=='__main__':main()
