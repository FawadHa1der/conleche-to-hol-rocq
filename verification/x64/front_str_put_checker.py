#!/usr/bin/env python3
"""Compose the entire actual optimized str_put_esc call with proved helpers."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Complete pinned str_put_esc successful-run refinement.  The
    optimized loop's helper contracts are proved for these actual functions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeTail
  AguaLFrontStrPutModel AguaLFrontStrPutExecution AguaCheckerSourceProgram AguaCheckerFrontUtf8
  AguaCheckerFrontEscape AguaCheckerFrontEscapeLoop.
Import ListNotations X64Words AguaL AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontStrPutModel AguaLFrontStrPutExecution.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_escape_read_contract : EscapeReadContract AguaCheckerSourceProgram "esc_one".
Proof. intros fuel state index ending values final Run;exact(checker_esc_one fuel state index ending values final Run). Qed.
Theorem checker_escape_write_contract : EscapeWriteContract AguaCheckerSourceProgram "utf8_put".
Proof. intros fuel state top count cp values final Run;exact(checker_utf8_put fuel state top count cp values final Run). Qed.
Theorem checker_str_put_escape fuel state start ending values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "str_put_esc" [start;ending] state=Ok(values,final) ->
  locals final=locals state /\
  strPutEscapeModel fuel escapeClasses (heap state) start ending=Some(values,heap final).
Proof.
  apply(str_put_escape_invoke AguaCheckerSourceProgram fuel escapeClasses "str_put_esc" "esc_one" "utf8_put");
    [exact checker_str_put_esc_lookup|exact checker_escape_read_contract|exact checker_escape_write_contract].
Qed.
Print Assumptions checker_str_put_escape.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontStrPut.v').write_text(TEXT)
    print('Generated complete actual optimized string writer refinement.')

if __name__=='__main__':main()
