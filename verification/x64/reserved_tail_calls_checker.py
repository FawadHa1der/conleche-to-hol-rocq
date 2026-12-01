#!/usr/bin/env python3
"""Recover all four original guarded reserved-initializer constructor calls."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);f=next(f for f in functions if f[0]=='intern_reserved_pins')
 writes=f[3][2][2][2]
 for _ in range(8):
  if writes[0]!='seq':raise ValueError('reserved tail structure changed')
  writes=writes[2]
 if writes[1][:3]!=['s64','128',['c','52']]:raise ValueError('reserved pin writes changed')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLReservedPinCall
 AguaCheckerSourceProgram AguaCheckerReservedNamesPrefix.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLReservedPinCall.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerReservedPinWrites:={Encoder('AguaCheckerSource',data).stmt(writes)}.
Theorem checker_reserved_tail_calls_definition:checkerReservedAfterNames=
 reservedCheckedCall 1 "intern_ls"[Const(W 0);Const(W 0)]
 (reservedCheckedCall 2 "intern_zero"[]
 (reservedCheckedCall 3 "intern_succ"[Var 2]
 (reservedCheckedCall 4 "intern_sort"[Var 3]checkerReservedPinWrites))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerReservedPinWrites.
Theorem checker_reserved_tail_calls fuel s signal final:
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerReservedAfterNames s=Ok(signal,final)->
 exists listValues listAfter zeroValues zeroAfter succValues succAfter sortValues sortAfter,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[W 0;W 0]s=Ok(listValues,listAfter)/\\
 U(hd(W 0)listValues)<4294967296/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_zero"[](setLocs listAfter[1%nat]listValues)=Ok(zeroValues,zeroAfter)/\\
 U(hd(W 0)zeroValues)<4294967296/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_succ"[hd(W 0)zeroValues](setLocs zeroAfter[2%nat]zeroValues)=Ok(succValues,succAfter)/\\
 U(hd(W 0)succValues)<4294967296/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_sort"[hd(W 0)succValues](setLocs succAfter[3%nat]succValues)=Ok(sortValues,sortAfter)/\\
 U(hd(W 0)sortValues)<4294967296/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerReservedPinWrites(setLocs sortAfter[4%nat]sortValues)=Ok(signal,final).
Proof.
 rewrite checker_reserved_tail_calls_definition;intro Run.
 destruct(reserved_checked_call AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)1 "intern_ls"[Const(W 0);Const(W 0)]_ s[W 0;W 0]signal final eq_refl Run)
 as(listValues & listAfter & ListCall & ListFit & Tail1).
 destruct(reserved_checked_call AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)2 "intern_zero"[]_(setLocs listAfter[1%nat]listValues)[]signal final eq_refl Tail1)
 as(zeroValues & zeroAfter & ZeroCall & ZeroFit & Tail2).
 destruct(reserved_checked_call AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)3 "intern_succ"[Var 2]_(setLocs zeroAfter[2%nat]zeroValues)[hd(W 0)zeroValues]signal final eq_refl Tail2)
 as(succValues & succAfter & SuccCall & SuccFit & Tail3).
 destruct(reserved_checked_call AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)4 "intern_sort"[Var 3]_(setLocs succAfter[3%nat]succValues)[hd(W 0)succValues]signal final eq_refl Tail3)
 as(sortValues & sortAfter & SortCall & SortFit & Tail4).
 exists listValues,listAfter,zeroValues,zeroAfter,succValues,succAfter,sortValues,sortAfter.
 exact(conj ListCall(conj ListFit(conj ZeroCall(conj ZeroFit(conj SuccCall(conj SuccFit(conj SortCall(conj SortFit Tail4)))))))).
Qed.
Print Assumptions checker_reserved_tail_calls.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedTailCalls.v').write_text(text)
 print('Generated exact list/zero/successor/sort calls and derived handle guards.')
if __name__=='__main__':main()
