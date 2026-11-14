#!/usr/bin/env python3
"""Check actual full string output size and physical tagged-pool bytes."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Exact actual string-function size and tagged-pool byte contracts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontEscapeLoopCode
  AguaLFrontUtf8Model AguaLFrontSourceStrPutCount AguaLFrontSourcePoolByte
  AguaCheckerSourceProgram AguaCheckerFrontUtf8 AguaCheckerFrontEscapeLoop AguaCheckerFrontStrPut Scan.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontEscapeLoopCode
  AguaLFrontUtf8Model AguaLFrontSourceStrPutCount AguaLFrontSourcePoolByte.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_str_put_output_count fuel state start ending values final :
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc"[start;ending]state=Ok(values,final) ->
  exists count,values=[poolTop(heap state);count] /\ U count<=U ending-U start.
Proof.
  apply(str_put_output_count AguaCheckerSourceProgram fuel escapeClasses "str_put_esc" "esc_one" "utf8_put");
    [exact checker_str_put_esc_lookup|exact checker_escape_read_contract|exact checker_escape_write_contract].
Qed.
Theorem checker_utf8_pool_byte fuel state top count cp values final n :
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"utf8_put"[top;count;cp]state=Ok(values,final) ->
  U(poolIndex top)+U count+Z.of_nat(List.length(utf8Words cp))<1099511627776 ->
  U cp<1114112 -> (n<List.length(utf8Words cp))%nat ->
  U(poolRead(heap final)(add top(add count(W(Z.of_nat n)))))=
    Z.of_nat(nth n(Scan.utf8Of(Z.to_nat(U cp)))0%nat).
Proof.
  intros Run Capacity Unicode Within.
  destruct(checker_utf8_put fuel state top count cp values final Run)as[Locals[advanced[Values Model]]].
  eapply utf8_put_pool_source_byte;[exact Capacity|exact Model|exact Unicode|exact Within].
Qed.
Print Assumptions checker_str_put_output_count.
Print Assumptions checker_utf8_pool_byte.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontStringBounds.v').write_text(TEXT)
    print('Generated actual string size and tagged-pool output contracts.')

if __name__=='__main__':main()
