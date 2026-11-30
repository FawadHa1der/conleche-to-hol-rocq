#!/usr/bin/env python3
"""Connect original constructor-name lookup to the exact source last-wins record."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportC X64Words AguaL AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontInductiveFindLastIndex AguaLFrontInductiveConstructorSearch AguaLFrontInductiveNameVectorSearch
 AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorStored AguaLFrontInductiveRecordOwnership
 AguaCheckerSourceProgram AguaCheckerFrontInductiveFindLast.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLFrontInductiveFindLastIndex AguaLFrontInductiveConstructorSearch AguaLFrontInductiveNameVectorSearch
 AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorStored AguaLFrontInductiveRecordOwnership.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub.
Theorem checker_inductive_constructor_lookup graph fuel s base target name names ctorBase records returned final:
 NameStores graph(heap s)->nameScratchOpen graph=false->FrontNameMeaning(heap s)target name->
 NameVector(heap s)base names->CtorVector(heap s)ctorBase records->List.length names=List.length records->
 Z.of_nat(List.length names)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ifl_find_last"[base;target;W(Z.of_nat(List.length names))]s=Ok(returned,final)->
 final=s/\((returned=[W 0;W 0]/\ExportC.findLastCtor name names records=None)\/
 exists index record,returned=[W 1;W(Z.of_nat index)]/\nth_error records index=Some record/\
 ExportC.findLastCtor name names records=Some record/\
 RecordOwned(heap final)(ctorAddress ctorBase index)(W 10)/\CtorStored(heap final)(ctorAddress ctorBase index)record).
Proof.
 intros Stores Closed Target Names Records Length Bound Run.
 destruct(checker_inductive_find_last fuel s base target(List.length names)returned final Bound Run)as[Final[Returned Greatest]].
 rewrite(physical_source graph(heap s)base target name names Stores Closed Target Names)in Returned.
 pose proof(source_constructor name names records Length)as Selected.
 split;[exact Final|destruct(sourceLastIndex name names)as[index|]eqn:Found].
 - destruct(nth_error records index)as[record|]eqn:Record.
   + cbn[selected]in Selected;rewrite Record in Selected;right;exists index,record;split;[exact Returned|split;[exact Record|split;[exact Selected|]]].
     rewrite Final;exact(Records index record Record).
   + pose proof(source_index_bound name names index Found)as Inside;apply nth_error_None in Record;lia.
 - left;split;[exact Returned|exact Selected].
Qed.
Print Assumptions checker_inductive_constructor_lookup.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveConstructorLookup.v').write_text(TEXT)
 print('Generated original reverse constructor lookup with exact source selection and selected record ownership.')
if __name__=='__main__':main()
