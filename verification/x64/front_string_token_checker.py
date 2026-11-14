#!/usr/bin/env python3
"""Join actual string scanning and escaped storage in the pinned checker."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Actual validated string tokens are written as the source parser's value. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLFrontInputList AguaLFrontSourceStringTokenPut AguaLFrontSourceStringTables AguaLFrontEscapeLoopCode
  AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLFrontNameTable AguaLFrontLevelTable AguaCheckerFrontScanString
  AguaCheckerFrontEscapeLoop AguaCheckerFrontStrPut AguaCheckerSourceProgram Scan ScanTypes.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLFrontInputList AguaLFrontSourceStringTokenPut AguaLFrontSourceStringTables AguaLFrontEscapeLoopCode
  AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLFrontNameTable AguaLFrontLevelTable.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_string_token_pool scanFuel putFuel state index cursor checked values final :
  PoolOK(heap state) ->
  Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram scanFuel)"scan_string"[index]state=Ok([cursor],checked) ->
  cursor<>W 0 ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"str_put_esc"
    [add index(W 1);sub cursor(W 1)]checked=Ok(values,final) ->
  exists count output,checked=state /\ values=[poolTop(heap state);count] /\
    Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
      ScanTypes.ok output(skipn(Z.to_nat(U cursor))(frontInput(heap state))) /\
    Scan.validUTF8 output=true /\ U count=Z.of_nat(List.length output) /\
    namePoolBytes(heap final)(poolTop(heap state))count=output /\
    PoolOK(heap final) /\ PoolPrefixAgree(heap state)(heap final)(poolTop(heap state)).
Proof.
  intros OK Size ScanRun Nonzero PutRun.
  destruct(checker_scan_string_source scanFuel state index[cursor]checked Size ScanRun)as[Cursor Same].
  injection Cursor as Cursor;subst checked.
  destruct(string_token_put AguaCheckerSourceProgram putFuel "str_put_esc" "esc_one" "utf8_put"
    state index cursor values final checker_str_put_esc_lookup checker_escape_read_contract
    checker_escape_write_contract OK Size Cursor Nonzero PutRun)as[count[output Facts]].
  exists count,output;split;[reflexivity|exact Facts].
Qed.
Theorem checker_str_put_source_tables names levels fuel state start ending values final nameHandles nameValues levelHandles levelValues :
  PoolOK(heap state) -> NamePoolBounded(heap state) -> NameLevelState names levels(heap state) ->
  FrontNameTable(heap state)nameHandles nameValues -> FrontLevelTable levels(heap state)levelHandles levelValues ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc"[start;ending]state=Ok(values,final) ->
  NameLevelState names levels(heap final) /\ NamePoolBounded(heap final) /\
  FrontNameTable(heap final)nameHandles nameValues /\ FrontLevelTable levels(heap final)levelHandles levelValues.
Proof.
  apply(str_put_source_tables names levels AguaCheckerSourceProgram fuel escapeClasses "str_put_esc" "esc_one" "utf8_put");
    [exact checker_str_put_esc_lookup|exact checker_escape_read_contract|exact checker_escape_write_contract].
Qed.
Print Assumptions checker_string_token_pool.
Print Assumptions checker_str_put_source_tables.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontStringToken.v').write_text(TEXT)
    print('Generated actual validated-token to physical-POOL correspondence.')

if __name__=='__main__':main()
