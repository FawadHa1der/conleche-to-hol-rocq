#!/usr/bin/env python3
"""Retain actual string-copy checks and identify physical UTF-8 output bytes."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual str_put_esc retains all plain-copy bounds, and actual utf8_put
    writes precisely the source UTF-8 bytes under the explicit cursor invariant. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontEscapeLoopCode
  AguaLFrontUtf8Model AguaLFrontUtf8ReadResult AguaLFrontSourceUtf8Read
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution
  AguaCheckerSourceProgram AguaCheckerFrontUtf8 AguaCheckerFrontEscapeLoop AguaCheckerFrontStrPut Scan.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontEscapeLoopCode
  AguaLFrontUtf8Model AguaLFrontUtf8ReadResult AguaLFrontSourceUtf8Read
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_str_put_checked fuel state start ending values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "str_put_esc" [start;ending] state=Ok(values,final) ->
  locals final=locals state /\
  strPutCheckedModel fuel escapeClasses (heap state) start ending=Some(values,heap final).
Proof.
  apply(str_put_checked_invoke AguaCheckerSourceProgram fuel escapeClasses "str_put_esc" "esc_one" "utf8_put");
    [exact checker_str_put_esc_lookup|exact checker_escape_read_contract|exact checker_escape_write_contract].
Qed.
Theorem checker_utf8_source_byte fuel state top count cp values final x n :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "utf8_put" [top;count;cp] state=Ok(values,final) ->
  Utf8CursorFits top count cp -> U cp<1114112 -> (n<List.length(utf8Words cp))%nat ->
  U x=U(add top count)-U(utf8Base top)+Z.of_nat n ->
  U(readWord(heap final)(tierA 0(utf8Tier top))x)=
    Z.of_nat(nth n(Scan.utf8Of(Z.to_nat(U cp)))0%nat).
Proof.
  intros Run Fits Unicode Within Address.
  destruct(checker_utf8_put fuel state top count cp values final Run)as[Locals[advanced[Values Model]]].
  eapply utf8_put_source_byte;[exact Fits|exact Model|exact Unicode|exact Within|exact Address].
Qed.
Theorem checker_utf8_interval_frame fuel state top count cp values final x :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "utf8_put" [top;count;cp] state=Ok(values,final) ->
  Utf8CursorFits top count cp ->
  (U x<U(add top count)-U(utf8Base top) \/
    U(add top count)-U(utf8Base top)+Z.of_nat(List.length(utf8Words cp))<=U x) ->
  readWord(heap final)(tierA 0(utf8Tier top))x=readWord(heap state)(tierA 0(utf8Tier top))x.
Proof.
  intros Run Fits Outside.
  destruct(checker_utf8_put fuel state top count cp values final Run)as[Locals[advanced[Values Model]]].
  eapply utf8_put_read_frame;[exact Fits|exact Model|exact Outside].
Qed.
Print Assumptions checker_str_put_checked.
Print Assumptions checker_utf8_source_byte.
Print Assumptions checker_utf8_interval_frame.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontStringOutput.v').write_text(TEXT)
    print('Generated actual string checked-loop and physical output contracts.')

if __name__=='__main__':main()
