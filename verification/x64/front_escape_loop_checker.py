#!/usr/bin/env python3
"""Link the optimized string loop syntax and its verified plain-run step."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Exact actual str_put_esc syntax and optimized plain-run step.
    This module does not yet claim complete loop/source unescape refinement. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeRun
  AguaCheckerSourceData AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeRun.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_escape_classes : AguaCheckerSourceData0001=escapeClasses.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_str_put_esc_definition : AguaCheckerSourceFn1551=exactStrPutEscape escapeClasses "esc_one" "utf8_put".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_str_put_esc_lookup : lookup AguaCheckerSourceProgram "str_put_esc"=
  Some(exactStrPutEscape escapeClasses "esc_one" "utf8_put").
Proof. rewrite <-checker_str_put_esc_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_escape_plain_run fuel state signal final :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) (escapeRunCode escapeClasses) state=Ok(signal,final) ->
  signal=Normal /\
  heap final=escapeRunMemory (heap state) escapeClasses (locals state 9) (locals state 10) (locals state 1) (locals state 4) (locals state 3) /\
  locals final 4=escapeScan (heap state) escapeClasses (locals state 1) (locals state 4) /\
  locals final 3=add (locals state 3) (sub (escapeScan (heap state) escapeClasses (locals state 1) (locals state 4)) (locals state 4)) /\
  (U(locals state 4)<=U(locals state 1) /\ U(locals state 1)<=Z.of_nat(List.length(bytes(heap state) 243)))%Z /\
  (forall n,n<>3%nat -> n<>4%nat -> n<>8%nat -> n<>11%nat -> n<>12%nat -> locals final n=locals state n).
Proof. apply escape_run_body. Qed.
Print Assumptions checker_escape_plain_run.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontEscapeLoop.v').write_text(TEXT)
    print('Generated actual string-loop syntax and plain-run step.')

if __name__=='__main__':main()
