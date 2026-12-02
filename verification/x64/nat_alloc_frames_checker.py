#!/usr/bin/env python3
"""Derive strong allocation frames from the actual pin/name/dependency calls."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    pins = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites AguaLNatPinsVector
 AguaLAllocationFrame AguaCheckerNatPins AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites AguaLAllocationFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord.
Theorem checker_nat_pins_allocation fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_pins"[]s=Ok(values,final)->
 AllocationFrame(heap s)(heap final).
Proof.
 intro Run;destruct(checker_nat_pins_source fuel s values final Run)
  as(base & first & second & Values & Locals & Base & Room & NoWrap & Header & A & B & C).
 pose proof(AguaLNatPinsVector.compose(heap s)base first second(heap final)A B C)as Written.
 apply(AguaLAllocationFrame.allocated(heap s)base(W 21)(AguaLNatPinsVector.pinValues(heap s))(heap final)).
 - exact Base.
 - exact Header.
 - change(U(W 21)=21%Z);reflexivity.
 - change((U base+21<wordModulus)%Z);exact NoWrap.
 - exact Written.
Qed.
Print Assumptions checker_nat_pins_allocation.
'''
    (args.output / 'AguaCheckerNatPinsAllocation.v').write_text(pins)
    for function_name, module, theorem, amount in [
        ('nat_op_names', 'AguaCheckerNatOpNames', 'checker_nat_op_names', 7),
        ('nat_div_mod_names', 'AguaCheckerNatDivModNames', 'checker_nat_div_mod_names', 8),
    ]:
        text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLAllocationFrame {module} AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAllocationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord.
Theorem {theorem}_allocation fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{function_name}"[]s=Ok(values,final)->
 AllocationFrame(heap s)(heap final).
Proof.
 intro Run;destruct({theorem}_execution fuel s values final Run)
  as(base & Values & Locals & Base & Room & NoWrap & Header & Written).
 apply(AguaLAllocationFrame.allocated(heap s)base(W {amount})({theorem}_values(heap s))(heap final)).
 - exact Base.
 - exact Header.
 - change(U(W {amount})={amount});reflexivity.
 - change(U base+{amount}<wordModulus);exact NoWrap.
 - exact Written.
Qed.
Print Assumptions {theorem}_allocation.
'''
        (args.output / (module + 'Allocation.v')).write_text(text)
    deps = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLNatDepsReads
 AguaLNatDepsDispatch AguaLNatDepsAllocation AguaCheckerIwAlloc AguaCheckerNatPins AguaCheckerNatPinsAllocation
 AguaCheckerNatDepsShape AguaCheckerNatDepsChoice AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord
 AguaLNatDepsReads.reads AguaLNatDepsDispatch.dispatch.
Theorem checker_nat_deps_allocation fuel query s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_deps"[query]s=Ok(values,final)->
 AllocationFrame(heap s)(heap final).
Proof.
 intro Run;destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_deps"
  (FunDecl 1 18 checkerNatDepsBody)[query]s values final checker_nat_deps_lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerNatDepsBody
  (State(heap s)(localsInit[query]))=Ok(signal,last))in Body.
 cbn[checkerNatDepsBody step evalArgs bind]in Body.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_pins"[]
  (State(heap s)(localsInit[query])))as[[returned mid]|failure]eqn:Call;cbn[bind]in Body;[|discriminate].
 pose proof(checker_nat_pins_allocation fuel(State(heap s)(localsInit[query]))returned mid Call)as PinsFrame.
 destruct(checker_nat_pins_vector fuel(State(heap s)(localsInit[query]))returned mid Call)
  as(base & Returned & Locals & Base & Room & NoWrap & Written & Reads & Top & Prefix & OtherFrame).
 subst returned;destruct mid as[middle middleLocals];cbn[heap locals]in Locals,PinsFrame;subst middleLocals.
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (AguaLNatDepsReads.reads 0 15(AguaLNatDepsDispatch.dispatch "iw_alloc" checkerNatDepsArms))
  (setLoc(State middle(localsInit[query]))1 base)=Ok(signal,last))in Body.
 pose proof(AguaLNatDepsReads.execution AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  15 0(AguaLNatDepsDispatch.dispatch "iw_alloc" checkerNatDepsArms)
  (setLoc(State middle(localsInit[query]))1 base)signal last Body)as Dispatch.
 pose proof(AguaLNatDepsAllocation.execution AguaCheckerSourceProgram fuel "iw_alloc" checkerNatDepsArms
  (AguaLNatDepsReads.loadedAll(setLoc(State middle(localsInit[query]))1 base)0 15)signal last
  checker_iw_alloc_lookup checker_nat_deps_arm_counts Dispatch)as LastFrame.
 rewrite AguaLNatDepsReads.heap_preserved in LastFrame;cbn[heap setLoc]in LastFrame.
 subst final;cbn[heap];exact(AguaLAllocationFrame.trans(heap s)middle(heap last)PinsFrame LastFrame).
Qed.
Print Assumptions checker_nat_deps_allocation.
'''
    (args.output / 'AguaCheckerNatDepsAllocation.v').write_text(deps)
    print('Generated four actual call allocation frames; no compiler invoked.')


if __name__ == '__main__':
    main()
