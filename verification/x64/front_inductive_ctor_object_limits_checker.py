#!/usr/bin/env python3
"""Bind initialized original constructor objects to complete strict source metadata and recursive arena preservation."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLFrontInputList ScanTypes ScanCursorResult ScanCursorIndCtor AguaLFrontSourceNatListWords
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectTrace AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveRecEnvironment AguaLFrontInductiveCtorSourceStep AguaLFrontInductiveCtorSourceEntry
 AguaCheckerSourceProgram AguaCheckerFrontInductiveObject AguaCheckerFrontInductiveObjectEntry AguaCheckerFrontInductiveCtorTraceLimits.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLFrontInputList ScanTypes ScanCursorResult AguaLFrontSourceNatListWords
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectTrace AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveRecEnvironment AguaLFrontInductiveCtorSourceStep AguaLFrontInductiveCtorSourceEntry.
From ConLeche Require Import AguaLFrontInductiveCtorLimits.
Import AguaLFrontInductiveCtorLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_ctor_object_limits fuel s start base returned final record ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 10)->
 readWord(heap s)(tier0 70)(add base(W 6))=W 0->readWord(heap s)(tier0 70)(add base(W 8))=W 0->
 ScanCursorIndCtor.scanIndCtor(frontInput(heap s))start=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[W(Z.of_nat start);W 1;base]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\CtorStored(heap final)base record/\CtorLimits record/\RecordPreserved(heap s)(heap final)base(W 10).
Proof.
 intros Size Owned First Second Parsed Run;destruct(ctor_source_entry _ _ _ _ Parsed)as[Start Source].
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(CursorRange:Z.of_nat(Datatypes.S start)<wordModulus)by lia.
 apply invoke_body with(fd:=exactIndObject)in Run;[|exact checker_inductive_object_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel;[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indObjectBody(State(heap s)(localsInit[W(Z.of_nat start);W 1;base]))=Ok(signal,last))in Body.
 destruct(checker_inductive_object_body fuel(State(heap s)(localsInit[W(Z.of_nat start);W 1;base]))signal last Size Body)
 as[count[position[Trace _]]].
 set(ready:=setLoc(setLoc(State(heap s)(localsInit[W(Z.of_nat start);W 1;base]))0(add(W(Z.of_nat start))(W 1)))3(W 1)).
 change(IndObjectTrace AguaCheckerSourceProgram ready true count signal last)in Trace.
 assert(Cursor:Z.to_nat(U(locals ready 0))=Datatypes.S start).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite natural_increment,U_W,Z.mod_small by lia;apply Nat2Z.id. }
 assert(SourceReady:ctorLoop(frontInput(heap ready))(Z.to_nat(U(locals ready 0)))true 0 initialCtor=Some(record,ending)).
 { rewrite Cursor;exact Source. }
 destruct(checker_inductive_ctor_trace_limits ready true count signal last Trace base 0 initialCtor record ending
 eq_refl eq_refl Owned(ctor_seen_empty (heap ready) base initialCtor eq_refl eq_refl First Second)(ctor_limits_empty initialCtor eq_refl eq_refl)Size SourceReady)as[Signal[Stored[Limits Preserved]]].
 subst signal final;cbn[retVal]in Returned;split;[exact Returned|split;[reflexivity|split;[exact Stored|split;assumption]]].
Qed.
Print Assumptions checker_inductive_ctor_object_limits.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveCtorObjectLimits.v').write_text(TEXT)
    print('Generated exact initialized original constructor object hydration with all metadata, both optional flag/value pairs and record preservation.')

if __name__=='__main__':main()
