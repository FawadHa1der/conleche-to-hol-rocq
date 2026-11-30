#!/usr/bin/env python3
"""Prove the pinned original constructor telescope loop computes exact source depth."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax ExportC X64Words AguaL AguaLArenaExprObservation
 AguaLArenaExprMeaningExtension AguaLFrontFullMemoryExprTable AguaLFrontDeclRowMeaning AguaLInductiveTelescope AguaCheckerExprView AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaExprObservation AguaLArenaExprMeaningExtension AguaLFrontFullMemoryExprTable AguaLFrontDeclRowMeaning AguaLInductiveTelescope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_telescope_definition:AguaCheckerSourceFn@TELE@=exactInductiveTelescope.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_telescope_lookup:lookup AguaCheckerSourceProgram "ind_pi_tele_len"=Some exactInductiveTelescope.
Proof. rewrite <-checker_inductive_telescope_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_telescope fuel names levels lists graph s budget h value returned final:
 ExprObserved graph(heap s)->FrontExprMeaning names levels lists graph h value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_pi_tele_len"[budget;h]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat(ExportC.indPiTeleLen value))]/\Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof. apply inductive_telescope;[exact checker_expr_view_lookup|exact checker_inductive_telescope_lookup]. Qed.
Theorem checker_inductive_telescope_readback fuel levels graph s budget h value returned final:
 ExprObserved graph(heap s)->FullExpressionReadback levels(heap s)h value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_pi_tele_len"[budget;h]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat(ExportC.indPiTeleLen value))]/\Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof.
 intros Observed[nf[lf[ef Readback]]]Run.
 pose proof(full_memory_expr_readback levels graph(heap s)nf lf ef h value Observed Readback)as Meaning.
 eapply checker_inductive_telescope;[exact Observed|exact Meaning|exact Run].
Qed.
Print Assumptions checker_inductive_telescope.
Print Assumptions checker_inductive_telescope_readback.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='ind_pi_tele_len')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@TELE@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerInductiveTelescope.v').write_text(text)
 print('Generated original ind_pi_tele_len source depth and no-wrap refinement.')
if __name__=='__main__':main()
