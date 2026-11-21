#!/usr/bin/env python3
"""Bind complete typed inductive field routing to the exact pinned ind_slot function."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL ScanTypes AguaLFrontKeyOracle
 AguaLFrontInductiveSlotCode AguaLFrontInductiveSlotExecution AguaLFrontInductiveSlotMeaning
 AguaCheckerSourceProgram @PART@.
Import ListNotations X64Words AguaL ScanTypes AguaLFrontKeyOracle
 AguaLFrontInductiveSlotCode AguaLFrontInductiveSlotExecution AguaLFrontInductiveSlotMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_slot_definition:AguaCheckerSourceFn@INDEX@=exactIndSlot.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_slot_lookup:lookup AguaCheckerSourceProgram "ind_slot"=Some exactIndSlot.
Proof. rewrite <-checker_inductive_slot_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_slot_execution fuel s kind key:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ind_slot"[kind;key]s=
 Ok(indSlotValues kind key,s).
Proof. apply ind_slot_invoke;exact checker_inductive_slot_lookup. Qed.
Theorem checker_inductive_slot_typed fuel s kind key:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ind_slot"
 [W(Z.of_nat(inductiveObjectCode kind));W(Z.of_nat(keyCode key))]s=Ok(inductiveSlotWords kind key,s).
Proof. rewrite checker_inductive_slot_execution,inductive_slot_meaning;reflexivity. Qed.
Print Assumptions checker_inductive_slot_execution.
Print Assumptions checker_inductive_slot_typed.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='ind_slot')
 text=TEXT.replace('@PART@',f'AguaCheckerSourcePart{i//32:03d}').replace('@INDEX@',f'{i:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveSlot.v').write_text(text)
 print('Generated complete exact inductive field routing for every typed object kind and every source key.')
if __name__=='__main__':main()
