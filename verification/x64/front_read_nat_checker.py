#!/usr/bin/env python3
"""Specialize the actual packed/scalar decimal reader and its source boundary."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''(** The pinned read_nat implementation, including the real NONE branch. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatDigits AguaLFrontDecimalReadValue
 AguaLFrontSourceReadNat AguaCheckerFrontReadNatCode AguaCheckerSourceProgram ScanCursorWord.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatDigits AguaLFrontDecimalReadValue AguaLFrontSourceReadNat.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_read_nat_execution fuel state index ending values final :
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"read_nat"[index;ending]state=Ok(values,final) ->
 exists value,readNatModel fuel(heap state)index ending=Some value /\ values=[value] /\ final=state.
Proof. apply read_nat_invoke;exact checker_read_nat_lookup. Qed.
Theorem checker_read_nat_decimal fuel state index ending values final start count :
 U index=Z.of_nat start -> U ending=Z.of_nat(start+count) ->
 (forall j,(start<=j<start+count)%nat ->48<=UB(nth j(bytes(heap state)243)(B 0))<=57) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"read_nat"[index;ending]state=Ok(values,final) ->
 values=[if U(add index(W 18))<?U ending then W 18446744073709551615
         else W(decimalValue(bytes(heap state)243)start count)] /\ final=state.
Proof.
 intros Index Ending Digits Run.
 destruct(checker_read_nat_execution fuel state index ending values final Run)as[value[Model[Values Final]]].
 rewrite (read_nat_model_digits fuel(heap state)index ending value start count Index Ending Digits Model)in Values;auto.
Qed.
Theorem checker_read_nat_accepted_source fuel state index ending value final start count :
 U index=Z.of_nat start -> U ending=Z.of_nat(start+count) ->
 (start+count<=List.length(bytes(heap state)243))%nat ->
 (forall j,(start<=j<start+count)%nat ->48<=UB(nth j(bytes(heap state)243)(B 0))<=57) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"read_nat"[index;ending]state=Ok([value],final) ->
 value<>W 18446744073709551615 ->
 (count<=18)%nat /\ Z.to_nat(U value)=ScanCursorWord.readNatAt(frontInput(heap state))start(start+count) /\ final=state.
Proof. apply read_nat_accepted_source;exact checker_read_nat_lookup. Qed.
Theorem checker_read_nat_long_rejected fuel state index ending values final start count :
 U index=Z.of_nat start -> U ending=Z.of_nat(start+count) ->(18<count)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"read_nat"[index;ending]state=Ok(values,final) ->
 values=[W 18446744073709551615] /\ final=state.
Proof. apply read_nat_long_rejected;exact checker_read_nat_lookup. Qed.
Print Assumptions checker_read_nat_execution.
Print Assumptions checker_read_nat_decimal.
Print Assumptions checker_read_nat_accepted_source.
Print Assumptions checker_read_nat_long_rejected.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    a.output.mkdir(parents=True,exist_ok=True)
    (a.output/'AguaCheckerFrontReadNat.v').write_text(TEXT)
    print('Generated exact actual read_nat execution, decimal value and accepted-source contracts.')
if __name__=='__main__':main()
