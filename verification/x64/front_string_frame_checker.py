#!/usr/bin/env python3
"""Prove the exact actual string-writer memory frame."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** The complete actual optimized string writer preserves all input bytes,
    globals, sizes and every word array outside POOL, plus CTL except its frontier. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLFrontStringWriteFrame AguaCheckerSourceProgram AguaCheckerFrontStrPut.
Import ListNotations AguaL AguaLFrontStringWriteFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_str_put_escape_frame fuel state start ending values final :
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel) "str_put_esc" [start;ending]state=Ok(values,final) ->
 locals final=locals state /\ StringWriteFrame(heap state)(heap final).
Proof.
 intro Run;destruct(checker_str_put_escape _ _ _ _ _ _ Run)as[Locals Model].
 split;[exact Locals|eapply str_put_model_frame;exact Model].
Qed.
Print Assumptions checker_str_put_escape_frame.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontStringFrame.v').write_text(TEXT)
    print('Generated actual string-writer memory-frame theorem.')

if __name__=='__main__':main()
