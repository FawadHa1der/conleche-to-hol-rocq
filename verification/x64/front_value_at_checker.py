#!/usr/bin/env python3
"""Verify value_at and join a successful actual key terminator to colon scanning."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Exact pinned colon/value reader and its actual key-end bounds. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontValueAtCode AguaLFrontSourceValueAt
 AguaCheckerSourcePart052 AguaCheckerSourceProgram AguaCheckerFrontDecimalLeaves AguaCheckerFrontKeyEnd
 ScanCursorKey ScanCursorValue.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontValueAtCode AguaLFrontSourceValueAt.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_value_at_definition : AguaCheckerSourceFn1669=exactValueAt "skip_ws".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_value_at_lookup : lookup AguaCheckerSourceProgram "value_at"=Some(exactValueAt "skip_ws").
Proof. rewrite <-checker_value_at_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram U W.
Theorem checker_value_at_source fuel s index ending values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->U ending<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"value_at"[index;ending]s=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorValue.valueAt(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U ending))))] /\ final=s.
Proof.
 apply(value_at_source_invoke AguaCheckerSourceProgram fuel "value_at" "skip_ws");
 [exact checker_value_at_lookup|exact checker_skip_ws_lookup].
Qed.
Theorem checker_key_end_inside fuel s index ending after :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"key_end"[index]s=Ok([ending],after) ->ending<>W 0 ->
 U ending<Z.of_nat(List.length(bytes(heap s)243)) /\ after=s.
Proof.
 intros Size Run Nonzero;destruct(checker_key_end_source fuel s index[ending]after Size Run)as[Value Same].
 injection Value as Value.
 set(e:=ScanCursorKey.keyEnd(frontInput(heap s))(Z.to_nat(U index)))in *.
 assert(E:(e<>0)%nat)by(intro Zero;rewrite Value,Zero in Nonzero;contradiction).
 destruct(ScanCursorKey.keyEnd_bounds(frontInput(heap s))(Z.to_nat(U index))E)as[Low High].
 change(e<List.length(frontInput(heap s)))%nat in High;unfold frontInput in High;rewrite length_map in High.
 split;[rewrite Value,word_constant_value;lia|exact Same].
Qed.
Theorem checker_key_value_sequence keyFuel valueFuel s index keyStart ending after values final :
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram keyFuel)"key_end"[keyStart]s=Ok([ending],after) ->ending<>W 0 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram valueFuel)"value_at"[index;ending]after=Ok(values,final) ->
 values=[W(Z.of_nat(ScanCursorValue.valueAt(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U ending))))] /\ final=s.
Proof.
 intros Size Key Nonzero Value;destruct(checker_key_end_inside keyFuel s keyStart ending after Size Key Nonzero)as[Inside Same].
 subst after;exact(checker_value_at_source valueFuel s index ending values final Size Inside Value).
Qed.
Print Assumptions checker_value_at_source.
Print Assumptions checker_key_value_sequence.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontValueAt.v').write_text(TEXT)
 print('Generated exact value_at and complete actual key/value call sequence.')
if __name__=='__main__':main()
