#!/usr/bin/env python3
"""Read original copied reserved-name bytes through the actual tagged pool."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBytes
 AguaLRomPoolMemory AguaLRomPutExecution AguaLRomPutInput AguaLRomPoolBytes
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerRomPutSource.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBytes
 AguaLRomPoolMemory AguaLRomPutExecution AguaLRomPutInput AguaLRomPoolBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke AguaCheckerSourceData0007.
Theorem checker_rom_put_name_bytes fuel s start count values final:
 PoolOK(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_put"[start;count]s=Ok(values,final)->
 values=[poolTop(heap s)]/\U start+U count<wordModulus/\
 namePoolBytes(heap final)(poolTop(heap s))count=
 List.map(fun index=>Z.to_nat(UB(getD(B 0)(bytes(heap s)244)(U start+Z.of_nat index))))(seq 0(Z.to_nat(U count))).
Proof.
 intros Pool Run.
 destruct(rom_put_invoke AguaCheckerSourceProgram "rom_put" AguaCheckerSourceData0007 fuel s start count values final checker_rom_put_lookup Run)
 as[Values[Locals[Memory Room]]].
 pose proof(rom_put_input AguaCheckerSourceProgram "rom_put" AguaCheckerSourceData0007 fuel s start count values final checker_rom_put_lookup Run)as Input.
 split;[exact Values|split;[exact Input|rewrite Memory;apply rom_pool_name_bytes;assumption]].
Qed.
Print Assumptions checker_rom_put_name_bytes.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomPutNameBytes.v').write_text(TEXT)
 print('Generated original ROM copy exact name-byte readback with derived input bounds.')
if __name__=='__main__':main()
