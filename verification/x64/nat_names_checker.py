#!/usr/bin/env python3
"""Bind both original operation-name list allocators, including exact stores."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    _, functions = read_program(source)
    args.output.mkdir(parents=True, exist_ok=True)
    for function_name, module, theorem, first, amount in [
        ('nat_op_names', 'AguaCheckerNatOpNames', 'checker_nat_op_names', 14, 7),
        ('nat_div_mod_names', 'AguaCheckerNatDivModNames', 'checker_nat_div_mod_names', 21, 8),
    ]:
        index = next(i for i, function in enumerate(functions) if function[0] == function_name)
        pairs = '[' + ';'.join(f'({i}%nat,{first+i}%nat)' for i in range(amount)) + ']'
        indices = '[' + ';'.join(f'{i}%nat' for i in range(amount)) + ']'
        values = '[' + ';'.join(f'readWord m(tier0 128)(add(W 1)(W {first+i}))' for i in range(amount)) + ']'
        text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites
 AguaLPinCalls AguaLNameSlice AguaCheckerPinAt AguaCheckerIwAlloc AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition {theorem}_body:=AguaLPinCalls.calls "pin_at" {pairs}
 (AguaLNameSlice.body "iw_alloc" {amount}%nat {indices}).
Definition {theorem}_values m:={values}.
Theorem {theorem}_definition:AguaCheckerSourceFn{index:04d}=FunDecl 0 {amount+1} {theorem}_body.
Proof. vm_compute;reflexivity. Qed.
Theorem {theorem}_lookup:lookup AguaCheckerSourceProgram "{function_name}"=Some(FunDecl 0 {amount+1} {theorem}_body).
Proof. rewrite <-{theorem}_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord.
Theorem {theorem}_execution fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{function_name}"[]s=Ok(values,final)->
 exists base,values=[base;W {amount}]/\\locals final=locals s/\\
 base=readWord(heap s)(tier0 1)(W 200)/\\
 U base+{amount}<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\\U base+{amount}<wordModulus/\\
 bound(W 200)(words(heap s)(tier0 1))=true/\\
 Writes base 0({theorem}_values(heap s))(iwAllocMemory(heap s)base(W {amount}))(heap final).
Proof.
 intro Run;destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{function_name}"
  (FunDecl 0 {amount+1} {theorem}_body)[]s values final {theorem}_lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel){theorem}_body
  (State(heap s)(localsInit[]))=Ok(signal,last))in Body.
 unfold {theorem}_body in Body.
 pose proof(AguaLPinCalls.execution AguaCheckerSourceProgram fuel "pin_at" {pairs}
  (AguaLNameSlice.body "iw_alloc" {amount}%nat {indices})(State(heap s)(localsInit[]))signal last
  checker_pin_at_lookup Body)as Slice.
 destruct(AguaLNameSlice.execution AguaCheckerSourceProgram fuel "iw_alloc" {amount}%nat {indices}
  (AguaLPinCalls.loadedAll(State(heap s)(localsInit[])){pairs})signal last checker_iw_alloc_lookup Slice)
  as(base & after & Base & Signal & Last & Room & NoWrap & Header & Written).
 rewrite(AguaLNameSlice.input_values {amount}%nat {indices}
  (AguaLPinCalls.loadedAll(State(heap s)(localsInit[])){pairs})base
  (iwAllocMemory(heap(AguaLPinCalls.loadedAll(State(heap s)(localsInit[])){pairs}))base(AguaLNameSlice.count {indices}))
  ltac:(repeat constructor;lia))in Written.
 cbn[AguaLPinCalls.loadedAll AguaLPinCalls.loaded setLoc heap locals map Nat.eqb]in Base,Room,NoWrap,Header,Written.
 change(U base+{amount}<=Z.of_nat(List.length(words(heap s)(tier0 200))))in Room.
 change(U base+{amount}<wordModulus)in NoWrap.
 subst signal last final;cbn[retVal heap locals]in Values.
 exists base;split;[exact Values|split;[reflexivity|split;[exact Base|split;[exact Room|split;[exact NoWrap|]]]]].
 exact(conj Header Written).
Qed.
Print Assumptions {theorem}_execution.
'''
        (args.output / f'{module}.v').write_text(text)
    print('Generated both original operation-name list allocations and stores.')


if __name__ == '__main__':
    main()
