#!/usr/bin/env python3
"""Prove the original telescope-result routine returns the source result expression handle."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax ExportC X64Words AguaL AguaLArenaExprObservation AguaLArenaExprMeaningExtension
 AguaLFrontFullMemoryExprTable AguaLFrontDeclRowMeaning AguaLFrontFullTypeReadback
 AguaLInductivePiResult AguaCheckerExprView AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaExprObservation AguaLArenaExprMeaningExtension
 AguaLFrontFullMemoryExprTable AguaLFrontDeclRowMeaning AguaLFrontFullTypeReadback AguaLInductivePiResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_pi_result_definition:AguaCheckerSourceFn@RESULT@=exactPiResult.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_pi_result_lookup:lookup AguaCheckerSourceProgram "pi_result_d"=Some exactPiResult.
Proof. rewrite <-checker_inductive_pi_result_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_pi_result fuel names levels lists graph s budget h value returned final:
 ExprObserved graph(heap s)->FrontExprMeaning names levels lists graph h value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pi_result_d"[budget;h]s=Ok(returned,final)->
 final=s/\exists result,returned=[result]/\FrontExprMeaning names levels lists graph result(ExportC.piResult value)/\
 Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof. apply pi_result;[exact checker_expr_view_lookup|exact checker_inductive_pi_result_lookup]. Qed.
Theorem checker_inductive_pi_result_readback fuel levels graph s budget h value returned final:
 ExprObserved graph(heap s)->FullExpressionReadback levels(heap s)h value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pi_result_d"[budget;h]s=Ok(returned,final)->
 final=s/\exists result,returned=[result]/\FullExpressionReadback levels(heap s)result(ExportC.piResult value)/\
 Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof.
 intros Observed[nf[lf[ef Readback]]]Run.
 pose proof(full_memory_expr_readback levels graph(heap s)nf lf ef h value Observed Readback)as Meaning.
 destruct(checker_inductive_pi_result fuel _ _ _ graph s budget h value returned final Observed Meaning Run)
 as[Final[result[Returned[Result Bound]]]].
 split;[exact Final|exists result;split;[exact Returned|split;[|exact Bound]]].
 destruct(full_type_readback levels graph(heap s)nf lf result(ExportC.piResult value)Observed Result)as[depth Read].
 exists nf,lf,depth;exact Read.
Qed.
Print Assumptions checker_inductive_pi_result_readback.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='pi_result_d')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@RESULT@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerInductivePiResult.v').write_text(text)
 print('Generated original pi_result_d exact source result-expression readback.')
if __name__=='__main__':main()
