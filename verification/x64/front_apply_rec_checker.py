#!/usr/bin/env python3
"""Verify complete actual apply_rec dispatch and read_nat sentinel errors."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''(** The pinned apply_rec function and real numeric rejection propagation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecGuards
 AguaLFrontApplyRecExecution AguaCheckerSourcePart001 AguaCheckerSourceProgram AguaCheckerFrontReadNat.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecGuards AguaLFrontApplyRecExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_apply_rec_definition : AguaCheckerSourceFn0040=exactApplyRec "apply_str" "apply_nnum" "apply_level".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_apply_rec_lookup : lookup AguaCheckerSourceProgram "apply_rec"=
 Some(exactApplyRec "apply_str" "apply_nnum" "apply_level").
Proof. rewrite <-checker_apply_rec_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_apply_rec_execution fuel state pl idx a c d :
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[pl;idx;a;c;d]state=
 applyRecRun AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_str" "apply_nnum" "apply_level" pl idx a c d state.
Proof. apply apply_rec_invoke;exact checker_apply_rec_lookup. Qed.
Theorem checker_apply_rec_long fuel state pl idx a c d :
 U pl<>0 ->U pl<>7 ->(idx=applyRecNone \/ a=applyRecNone) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[pl;idx;a;c;d]state=
 Error(Aborted(W 580)).
Proof. apply(apply_rec_long_invoke AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level");exact checker_apply_rec_lookup. Qed.
Theorem checker_apply_rec_long_c fuel state pl idx a c d :
 (U pl=2 \/ U pl=4 \/ U pl=5) ->c=applyRecNone ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[pl;idx;a;c;d]state=
 Error(Aborted(W 580)).
Proof. apply(apply_rec_long_c_invoke AguaCheckerSourceProgram fuel "apply_rec" "apply_str" "apply_nnum" "apply_level");exact checker_apply_rec_lookup. Qed.
Theorem checker_long_number_apply_rec readFuel applyFuel state index ending value after start count pl idx c d :
 U index=Z.of_nat start ->U ending=Z.of_nat(start+count) ->(18<count)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram readFuel)"read_nat"[index;ending]state=Ok([value],after) ->
 U pl<>0 ->U pl<>7 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S applyFuel))"apply_rec"[pl;idx;value;c;d]after=
 Error(Aborted(W 580)).
Proof.
 intros Index Ending Long Read Nonzero Nonmeta.
 destruct(checker_read_nat_long_rejected readFuel state index ending[value]after start count Index Ending Long Read)as[Value Same].
 injection Value as Value;apply checker_apply_rec_long;[exact Nonzero|exact Nonmeta|right;exact Value].
Qed.
Theorem checker_apply_rec_meta fuel state idx a c d :
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[W 7;idx;a;c;d]state=Ok([W 0],state).
Proof. rewrite checker_apply_rec_execution;reflexivity. Qed.
Print Assumptions checker_apply_rec_execution.
Print Assumptions checker_long_number_apply_rec.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontApplyRec.v').write_text(TEXT)
 print('Generated complete apply_rec dispatch and actual long-number rejection.')
if __name__=='__main__':main()
