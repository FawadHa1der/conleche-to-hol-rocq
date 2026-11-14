#!/usr/bin/env python3
"""Specialize complete physical string output to the pinned checker program."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual pinned checker str_put_esc: exact source output in the physical pool. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLFrontInputSlice AguaLFrontSourceStrPutOutput AguaLFrontStrPutPool
  AguaCheckerSourceProgram AguaCheckerFrontEscapeLoop AguaCheckerFrontStrPut Scan.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLFrontInputSlice AguaLFrontSourceStrPutOutput AguaLFrontStrPutPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_str_put_source_output fuel state start ending values final :
  PoolOK(heap state) ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc"[start;ending]state=Ok(values,final) ->
  exists count output,values=[poolTop(heap state);count] /\
    Scan.unescape(frontRemaining(heap state)ending start)=Some output /\
    U count=Z.of_nat(List.length output) /\
    namePoolBytes(heap final)(poolTop(heap state))count=output /\
    PoolOK(heap final) /\ PoolPrefixAgree(heap state)(heap final)(poolTop(heap state)).
Proof.
  apply(str_put_source_output AguaCheckerSourceProgram fuel "str_put_esc" "esc_one" "utf8_put");
    [exact checker_str_put_esc_lookup|exact checker_escape_read_contract|exact checker_escape_write_contract].
Qed.
Theorem checker_str_put_live_name_bytes fuel state start ending values final offset size :
  PoolOK(heap state) ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc"[start;ending]state=Ok(values,final) ->
  PoolSliceLive(heap state)offset size -> namePoolBytes(heap final)offset size=namePoolBytes(heap state)offset size.
Proof.
  apply(str_put_live_name_bytes AguaCheckerSourceProgram fuel
    AguaLFrontEscapeLoopCode.AguaLFrontEscapeLoopCode.escapeClasses "str_put_esc" "esc_one" "utf8_put");
    [exact checker_str_put_esc_lookup|exact checker_escape_read_contract|exact checker_escape_write_contract].
Qed.
Print Assumptions checker_str_put_source_output.
Print Assumptions checker_str_put_live_name_bytes.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned checker program changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontStringSource.v').write_text(TEXT)
    print('Generated exact actual string source-output and live-byte contracts.')

if __name__ == '__main__':
    main()
