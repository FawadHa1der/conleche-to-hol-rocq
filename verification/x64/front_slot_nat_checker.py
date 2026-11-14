#!/usr/bin/env python3
"""Verify actual slot_nat and recover an exact source JSON-number parse."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Pinned numeric-field validation and exact source number recovery. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSourceSlotNat
 AguaCheckerSourcePart047 AguaCheckerSourceProgram AguaCheckerFrontDecimalLeaves Scan ScanCursor.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSourceSlotNat.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_slot_nat_definition : AguaCheckerSourceFn1522=exactSlotNat "num_end".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_slot_nat_lookup : lookup AguaCheckerSourceProgram "slot_nat"=Some(exactSlotNat "num_end").
Proof. rewrite <-checker_slot_nat_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram U W.
Theorem checker_slot_nat_source fuel s key index values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"slot_nat"[key;index]s=Ok(values,final) ->
 values=[W(Z.of_nat(numberSlot(frontInput(heap s))(Z.to_nat(U key))(Z.to_nat(U index))))] /\ final=s.
Proof.
 apply(slot_nat_source_invoke AguaCheckerSourceProgram fuel "slot_nat" "num_end" "skip_digits");
 [exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup].
Qed.
Theorem checker_slot_nat_parsed fuel s key index ending final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"slot_nat"[key;index]s=Ok([ending],final) ->ending<>W 0 ->
 exists cursor, ending=W(Z.of_nat cursor) /\ (Z.to_nat(U key)<cursor)%nat /\
 Scan.naiveNum(skipn(Z.to_nat(U index))(frontInput(heap s)))=
 Some(ScanCursor.readNat(frontInput(heap s))(Z.to_nat(U index))0,skipn cursor(frontInput(heap s))) /\ final=s.
Proof.
 intros Size Run Nonzero;destruct(checker_slot_nat_source fuel s key index[ending]final Size Run)as[Value Same].
 injection Value as Value.
 set(cursor:=numberSlot(frontInput(heap s))(Z.to_nat(U key))(Z.to_nat(U index)))in *.
 assert(Positive:cursor<>0%nat)by(intro Zero;rewrite Value,Zero in Nonzero;contradiction).
 destruct(number_slot_parsed(frontInput(heap s))(Z.to_nat(U key))(Z.to_nat(U index))Positive)as[Progress Parsed].
 exists cursor;repeat split;assumption.
Qed.
Print Assumptions checker_slot_nat_parsed.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontSlotNat.v').write_text(TEXT)
 print('Generated exact slot_nat and source JSON-number recovery.')
if __name__=='__main__':main()
