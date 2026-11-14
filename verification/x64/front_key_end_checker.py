#!/usr/bin/env python3
"""Verify exact pinned key_end and its source scanner correspondence."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Exact pinned key terminator and all 256 class-table bytes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyEndCode AguaLFrontSourceKeyEnd
 AguaCheckerSourcePart027 AguaCheckerSourceProgram ScanCursorKey.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyEndCode AguaLFrontSourceKeyEnd.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_key_end_definition : AguaCheckerSourceFn0877=exactKeyEnd.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_key_end_lookup : lookup AguaCheckerSourceProgram "key_end"=Some exactKeyEnd.
Proof. rewrite <-checker_key_end_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_key_end_source fuel s index values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"key_end"[index]s=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorKey.keyEnd(frontInput(heap s))(Z.to_nat(U index))))] /\ final=s.
Proof. apply key_end_source_invoke;exact checker_key_end_lookup. Qed.
Print Assumptions checker_key_end_definition.
Print Assumptions checker_key_end_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontKeyEnd.v').write_text(TEXT)
 print('Generated exact key_end literal/source contracts.')
if __name__=='__main__':main()
