#!/usr/bin/env python3
"""Derive source parsing from actual front_line acceptance, with constructed parser calls."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** The actual pinned front_line invocation rejects every failed source
    parse. Successful non-rejection therefore constructs the source record;
    no parser-success or parser-call observation is a premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFuel AguaLFrontInputList AguaLFrontLineRecInvocation
 AguaLFrontSourceLineFields AguaLFrontSourceLineReject AguaLFrontAllFileRecord AguaLFrontAllFileTotal
 AguaCheckerSourceProgram AguaCheckerFrontLineDriver AguaCheckerFrontLineSource AguaCheckerFrontLineRecCalls
 AguaCheckerFrontLineRecComplete ScanTypes ScanCursorResult ScanFastLineNatural.
Import ListNotations X64Words AguaL AguaLFuel AguaLFrontInputList AguaLFrontLineRecInvocation
 AguaLFrontSourceLineFields AguaLFrontSourceLineReject AguaLFrontAllFileRecord AguaLFrontAllFileTotal
 ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke checkerLineReaders sourceLineReaders lineRecValue checkerLineRecBudget.
Theorem checker_front_line_source_failure fuel index s tag position:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U index))=Failure tag position->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[index]s=
 Ok([W 0;W 0],s).
Proof.
 intros Size Enough Failure;rewrite checker_front_line_run by assumption.
 rewrite checker_line_readers_source;apply source_line_failure_rejects_actual_front_line with(tag:=tag)(position:=position);[lia|exact Failure].
Qed.
Theorem checker_front_line_nonreject_source fuel index s values after:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 values<>[W 0;W 0]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_line"[index]s=Ok(values,after)->
 exists record ending,
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U index))=Success(allFileScanLine record)ending.
Proof.
 intros Size Nonreject Run.
 destruct(ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U index)))as[line ending|tag position]eqn:Parse.
 - destruct(line_represented line)as[record Line];exists record,ending;rewrite Line;reflexivity.
 - set(later:=(fuel+checkerLineRecBudget(heap s))%nat).
   assert(Extended:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S later)))"front_line"[index]s=Ok(values,after)).
   { eapply(@invoke_extends AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S later)))).
     - intros command state result Call;eapply exec_success_more;[|exact Call];unfold later;lia.
     - exact Run. }
   rewrite(checker_front_line_source_failure later index s tag position Size ltac:(unfold later;lia)Parse)in Extended.
   injection Extended as Values State;congruence.
Qed.
Print Assumptions checker_front_line_source_failure.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned staged source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLineAcceptedSource.v').write_text(TEXT)
 print('Generated actual frontend non-rejection/source-parse correspondence; source-only, not compiled.')
if __name__=='__main__':main()
