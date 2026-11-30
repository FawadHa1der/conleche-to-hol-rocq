#!/usr/bin/env python3
"""Bind initialized original type-object objects to complete strict source metadata and recursive arena preservation."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontInputList ScanTypes ScanCursorResult ScanCursorIndType AguaLFrontSourceNatListWords
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectTrace AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveTypeStored AguaLFrontInductiveRecEnvironment AguaLFrontInductiveTypeSourceStep AguaLFrontInductiveTypeSourceEntry
 AguaCheckerSourceProgram AguaCheckerFrontInductiveObject AguaCheckerFrontInductiveObjectEntry AguaCheckerFrontInductiveTypeTraceLimits.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontInputList ScanTypes ScanCursorResult AguaLFrontSourceNatListWords
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectTrace AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveTypeStored AguaLFrontInductiveRecEnvironment AguaLFrontInductiveTypeSourceStep AguaLFrontInductiveTypeSourceEntry.
From ConLeche Require Import AguaLFrontInductiveTypeLimits.
Import AguaLFrontInductiveTypeLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_type_object_limits fuel s start base returned final record ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 11)->WorkReady(heap s)71->
 ScanCursorIndType.scanIndType(frontInput(heap s))start=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[W(Z.of_nat start);W 0;base]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\TypeStored(heap final)base record/\TypeLimits record/\RecPreserved(heap s)(heap final)base.
Proof.
 intros Size Owned Lists Parsed Run;destruct(type_source_entry _ _ _ _ Parsed)as[Start Source].
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(CursorRange:Z.of_nat(Datatypes.S start)<wordModulus)by lia.
 apply invoke_body with(fd:=exactIndObject)in Run;[|exact checker_inductive_object_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel;[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indObjectBody(State(heap s)(localsInit[W(Z.of_nat start);W 0;base]))=Ok(signal,last))in Body.
 destruct(checker_inductive_object_body fuel(State(heap s)(localsInit[W(Z.of_nat start);W 0;base]))signal last Size Body)
 as[count[position[Trace _]]].
 set(ready:=setLoc(setLoc(State(heap s)(localsInit[W(Z.of_nat start);W 0;base]))0(add(W(Z.of_nat start))(W 1)))3(W 1)).
 change(IndObjectTrace AguaCheckerSourceProgram ready true count signal last)in Trace.
 assert(Cursor:Z.to_nat(U(locals ready 0))=Datatypes.S start).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite natural_increment,U_W,Z.mod_small by lia;apply Nat2Z.id. }
 assert(SourceReady:typeLoop(frontInput(heap ready))(Z.to_nat(U(locals ready 0)))true 0 initialType=Some(record,ending)).
 { rewrite Cursor;exact Source. }
 destruct(checker_inductive_type_trace_limits ready true count signal last Trace base 0 initialType record ending
 eq_refl eq_refl Owned Lists(type_seen_empty _ _ _)(type_limits_empty _)Size SourceReady)as[Signal[Stored[Limits Preserved]]].
 subst signal final;cbn[retVal]in Returned;split;[exact Returned|split;[reflexivity|split;[exact Stored|split;assumption]]].
Qed.
Print Assumptions checker_inductive_type_object_limits.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveTypeObjectLimits.v').write_text(TEXT)
    print('Generated exact initialized original type-object object hydration with all metadata, optional all field and recursive arena preservation.')

if __name__=='__main__':main()
