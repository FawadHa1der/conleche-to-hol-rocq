#!/usr/bin/env python3
"""Connect original hoist index primitives to the canonical source-name index."""
import argparse
from pathlib import Path

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning AguaLHoistMemoRelation AguaLHoistFrame
 AguaLHoistIndexGet AguaLHoistIndexInsert AguaLHoistSourceIndex
 AguaCheckerSourceProgram AguaCheckerHoistIndexGet AguaCheckerHoistIndexInsert AguaCheckerHoistIndexFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFrontNameMeaning AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistIndexGet AguaLHoistIndexInsert AguaLHoistSourceIndex.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_ix_source_name fuel s key name index table values final:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table index->FrontNameMeaning(heap s)key name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_ix"[key]s=Ok(values,final)->
 values=[match SourceHoistIndex.get index name with None=>W 0|Some position=>indexWord position end]/\final=s.
Proof.
 intros Relation Meaning Name Run.
 destruct(checker_hoist_ix_source fuel s key values final table Relation(name_allowed(heap s)key name Name)Run)as[Values Final].
 rewrite(lookup_meaning(heap s)table index key name Meaning Name)in Values;exact(conj Values Final).
Qed.
Theorem checker_hoist_ins_source_name names levels fuel s key name position sourcePosition index table values final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->IndexMeaning(heap s)table index->FrontNameMeaning(heap s)key name->
 U position=Z.of_nat sourcePosition->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_ins"[key;position]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\NameLevelState names levels(heap final)/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap final)(insertFirst table key(add position(W 1)))/\
 IndexMeaning(heap final)(insertFirst table key(add position(W 1)))(SourceHoistIndex.addFirst index name sourcePosition)/\
 HoistFrame(heap s)(heap final)/\words(heap final)(tier0 200)=words(heap s)(tier0 200)/\
 readWord(heap final)(tier0 1)(W 200)=readWord(heap s)(tier0 1)(W 200).
Proof.
 intros Before Closed Relation Meaning Name Position Run.
 destruct(checker_hoist_ins_source fuel s key position values final table Relation(name_allowed(heap s)key name Name)Run)
 as[Values[Locals[Result Frame]]].
 pose proof(AguaLHoistFrame.shared names levels(heap s)(heap final)Frame Before)as After.
 pose proof(insert_meaning names(heap s)table index key name position sourcePosition(state_names _ _ _ Before)Closed Name Meaning Position)as Added.
 pose proof(AguaLHoistSourceIndex.frame names(heap s)(heap final)_ _(state_names _ _ _ Before)(state_names _ _ _ After)Added)as AddedAfter.
 destruct(checker_hoist_index_frame "hoist_ins" fuel[key;position]s values final checker_hoist_index_hoist_ins_member Run)
 as[Rows[Params[Workspace[Frontier Bytes]]]].
 exact(conj Values(conj Locals(conj After(conj Result(conj AddedAfter(conj Frame(conj Workspace Frontier))))))).
Qed.
Print Assumptions checker_hoist_ix_source_name.
Print Assumptions checker_hoist_ins_source_name.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistSourceIndex.v').write_text(text)
 print('Generated original canonical source-name lookup and first-source-position insertion correspondence.')
if __name__=='__main__':main()
