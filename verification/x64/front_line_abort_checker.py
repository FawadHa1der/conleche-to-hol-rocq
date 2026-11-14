#!/usr/bin/env python3
"""Check exact front_line and preserve the actual numeric abort on parsed paths."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Pinned whole front_line numeric abort, under explicit actual parser observations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontSkipCode
 AguaLFrontLineCode AguaLFrontLineEndAbort AguaLFrontLineBodyAbort AguaLFrontLineInvokeAbort
 AguaCheckerSourceProgram AguaCheckerSourcePart016 AguaCheckerFrontApplyRec AguaCheckerFrontDecimalLeaves.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontSkipCode
 AguaLFrontLineCode AguaLFrontLineEndAbort AguaLFrontLineBodyAbort AguaLFrontLineInvokeAbort.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_front_line_definition : AguaCheckerSourceFn0531=
 exactFrontLine "skip_ws" "line_rec" "apply_dline" "apply_rec" "apply_expr".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_front_line_lookup : lookup AguaCheckerSourceProgram "front_line"=
 Some(exactFrontLine "skip_ws" "line_rec" "apply_dline" "apply_rec" "apply_expr").
Proof. rewrite <-checker_front_line_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_front_line_long fuel s index skipValues skipped j pl idx a c d parsed endValues endState :
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"skip_ws"[index](frontLineEntry s index)=Ok(skipValues,skipped) ->
 U(skipValue(heap s)whitespaceClasses index)<U(len8(heap s)243) ->
 ld8(heap s)243(skipValue(heap s)whitespaceClasses index)=Ok(W 123) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"line_rec"
  [add(skipValue(heap s)whitespaceClasses index)(W 1)](frontLineStart(frontLineEntry s index))=Ok([j;pl;idx;a;c;d],parsed) ->
 U j<>0 ->0<U pl<7 ->(idx=applyRecNone \/ a=applyRecNone) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"skip_ws"[j](frontLineFields parsed j pl idx a c d)=Ok(endValues,endState) ->
 LineEndGood(heap parsed)(skipValue(heap parsed)whitespaceClasses j) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[index]s=Error(Aborted(W 580)).
Proof.
 apply(front_line_invoke_long AguaCheckerSourceProgram fuel "front_line" "skip_ws" "line_rec" "apply_dline" "apply_rec" "apply_expr"
  "apply_str" "apply_nnum" "apply_level");
 [exact checker_front_line_lookup|exact checker_skip_ws_lookup|exact checker_apply_rec_lookup].
Qed.
Print Assumptions checker_front_line_long.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLineAbort.v').write_text(TEXT)
 print('Generated exact front_line definition and actual parsed-path abort propagation.')
if __name__=='__main__':main()
