#!/usr/bin/env python3
"""Prove the actual checked ROM word reader returns one word without changing state."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);idx=next(i for i,f in enumerate(functions)if f[0]=='rom_u64')
 text=fr'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLHeapReadOnly
 AguaCheckerSourceProgram AguaCheckerSourcePart{idx//32:03d}.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLHeapReadOnly.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_rom_u64_lookup:lookup AguaCheckerSourceProgram "rom_u64"=Some AguaCheckerSourceFn{idx:04d}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_rom_u64_read_only:heapReadOnlyb(body AguaCheckerSourceFn{idx:04d})=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub ld8x8 evalBin.
Theorem checker_rom_u64_reader fuel s start values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_u64"[start]s=Ok(values,final)->
 final=s/\exists value,values=[value]/\ld8x8(heap s)(ArrBytes 244)start=Ok value.
Proof.
 intro Run;pose proof(heap_read_only_invoke AguaCheckerSourceProgram fuel "rom_u64" AguaCheckerSourceFn{idx:04d}[start]s values final checker_rom_u64_lookup checker_rom_u64_read_only Run)as Final.
 split;[exact Final|].
 apply invoke_body with(fd:=AguaCheckerSourceFn{idx:04d})in Run;[|exact checker_rom_u64_lookup].
 destruct Run as[signal[last[Body[Values Output]]]];destruct fuel as[|k];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)(body AguaCheckerSourceFn{idx:04d})(State(heap s)(localsInit[start]))=Ok(signal,last))in Body.
 cbn[AguaCheckerSourceFn{idx:04d} body step evalC evalE evalArgs evalCmp bind localsInit nth locals setLoc heap Nat.eqb]in Body.
 repeat match type of Body with context[if ?guard then _ else _]=>destruct guard eqn:?;cbn[bind]in Body;try discriminate end.
 cbv beta iota zeta delta[heap locals localsInit nth Nat.eqb]in Body.
 match type of Body with context[ld8x8 ?memory ?source ?index]=>destruct(ld8x8 memory source index)as[value|error]eqn:Read end;cbn[bind setLoc locals Nat.eqb]in Body;[|discriminate].
 injection Body as Signal Last;subst signal last;cbn[retVal]in Values;exists value;exact(conj Values Read).
Qed.
Print Assumptions checker_rom_u64_reader.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomU64Reader.v').write_text(text)
 print('Generated original checked ROM word reader and exact state frame.')
if __name__=='__main__':main()
