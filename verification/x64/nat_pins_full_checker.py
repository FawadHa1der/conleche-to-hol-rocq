#!/usr/bin/env python3
"""Bind the original twenty-one-pin allocation and three literal block calls."""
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
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    index = next(i for i, function in enumerate(functions) if function[0] == 'nat_op_pins')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites
 AguaLNatPinsA AguaLNatPinsB AguaLNatPinsC AguaLNatPins AguaLNatPinsVector AguaLHoistFrame AguaCheckerIwAlloc AguaCheckerPinAt
 AguaCheckerNatPinsA AguaCheckerNatPinsB AguaCheckerNatPinsC AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites AguaLNatPins.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_nat_pins_definition:AguaCheckerSourceFn{index:04d}=exactPins "iw_alloc" "nat_op_pins_a" "nat_op_pins_b" "nat_op_pins_c".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_nat_pins_lookup:lookup AguaCheckerSourceProgram "nat_op_pins"=
 Some(exactPins "iw_alloc" "nat_op_pins_a" "nat_op_pins_b" "nat_op_pins_c").
Proof. rewrite <-checker_nat_pins_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_nat_pins_source fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_pins"[]s=Ok(values,final)->
 exists base first second,
 values=[base]/\\locals final=locals s/\\base=readWord(heap s)(tier0 1)(W 200)/\\
 U base+21<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\\U base+21<wordModulus/\\
 bound(W 200)(words(heap s)(tier0 1))=true/\\
 Writes base 0(AguaLNatPinsA.pinValues(iwAllocMemory(heap s)base(W 21)))
  (iwAllocMemory(heap s)base(W 21))first/\\
 Writes(add base(W 8))0(AguaLNatPinsB.pinValues first)first second/\\
 Writes(add base(W 15))0(AguaLNatPinsC.pinValues second)second(heap final).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "nat_op_pins" "iw_alloc"
  "nat_op_pins_a" "nat_op_pins_b" "nat_op_pins_c" "pin_at" s values final
  checker_nat_pins_lookup checker_iw_alloc_lookup checker_nat_pins_a_lookup
  checker_nat_pins_b_lookup checker_nat_pins_c_lookup checker_pin_at_lookup Run).
Qed.
Print Assumptions checker_nat_pins_source.
Theorem checker_nat_pins_vector fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_pins"[]s=Ok(values,final)->
 exists base,values=[base]/\\locals final=locals s/\\base=readWord(heap s)(tier0 1)(W 200)/\\
 U base+21<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\\U base+21<wordModulus/\\
 Writes base 0(AguaLNatPinsVector.pinValues(heap s))(iwAllocMemory(heap s)base(W 21))(heap final)/\\
 (forall position value,nth_error(AguaLNatPinsVector.pinValues(heap s))position=Some value->
  readWord(heap final)(tier0 200)(add base(W(Z.of_nat position)))=value)/\\
 readWord(heap final)(tier0 1)(W 200)=add base(W 21)/\\
 (forall query,U query<U base->readWord(heap final)(tier0 200)query=readWord(heap s)(tier0 200)query)/\\
 AguaLHoistFrame.HoistFrame(heap s)(heap final).
Proof.
 intro Run;destruct(checker_nat_pins_source fuel s values final Run)
  as(base & first & second & Values & Locals & Base & Room & NoWrap & Header & A & B & C).
 pose proof(AguaLNatPinsVector.compose(heap s)base first second(heap final)A B C)as Written.
 exists base;split;[exact Values|split;[exact Locals|split;[exact Base|split;[exact Room|split;[exact NoWrap|]]]]].
 split;[exact Written|split].
 - intros position value Found;exact(AguaLNatPinsVector.readable(heap s)base(heap final)position value Written NoWrap Found).
 - split;[exact(AguaLNatPinsVector.frontier(heap s)base(heap final)Written Header)|split].
   + intros query Below;exact(AguaLNatPinsVector.prefix(heap s)base(heap final)query Written NoWrap Below).
   + exact(AguaLNatPinsVector.frame(heap s)base(heap final)Written).
Qed.
Print Assumptions checker_nat_pins_vector.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNatPins.v').write_text(text)
    print('Generated the actual allocated twenty-one-pin vector call binding.')


if __name__ == '__main__':
    main()
