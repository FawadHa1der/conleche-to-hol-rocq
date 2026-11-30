#!/usr/bin/env python3
"""Prove the original sort-telescope routine returns the source optional depth."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax ExportC X64Words AguaL AguaLArenaExprObservation AguaLArenaExprMeaningExtension
 AguaLFrontFullMemoryExprTable AguaLFrontDeclRowMeaning AguaLInductivePiSort AguaCheckerExprView AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaExprObservation AguaLArenaExprMeaningExtension
 AguaLFrontFullMemoryExprTable AguaLFrontDeclRowMeaning AguaLInductivePiSort.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_pi_sort_definition:AguaCheckerSourceFn@SORT@=exactPiSort.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_pi_sort_lookup:lookup AguaCheckerSourceProgram "pi_sort_tele_len"=Some exactPiSort.
Proof. rewrite <-checker_inductive_pi_sort_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_pi_sort fuel names levels lists graph s budget h value returned final:
 ExprObserved graph(heap s)->FrontExprMeaning names levels lists graph h value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pi_sort_tele_len"[budget;h]s=Ok(returned,final)->
 final=s/\returned=sortTeleReply(ExportC.piSortTeleLen value)/\Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof. apply pi_sort;[exact checker_expr_view_lookup|exact checker_inductive_pi_sort_lookup]. Qed.
Theorem checker_inductive_pi_sort_readback fuel levels graph s budget h value returned final:
 ExprObserved graph(heap s)->FullExpressionReadback levels(heap s)h value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pi_sort_tele_len"[budget;h]s=Ok(returned,final)->
 final=s/\returned=sortTeleReply(ExportC.piSortTeleLen value)/\Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof.
 intros Observed[nf[lf[ef Readback]]]Run.
 pose proof(full_memory_expr_readback levels graph(heap s)nf lf ef h value Observed Readback)as Meaning.
 eapply checker_inductive_pi_sort;[exact Observed|exact Meaning|exact Run].
Qed.
Theorem checker_inductive_pi_sort_some fuel levels graph s budget h value count returned final:
 ExprObserved graph(heap s)->FullExpressionReadback levels(heap s)h value->ExportC.piSortTeleLen value=Some count->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pi_sort_tele_len"[budget;h]s=Ok(returned,final)->
 final=s/\returned=[W 1;W(Z.of_nat count)]/\Z.of_nat count<U budget.
Proof.
 intros Observed Readback Source Run.
 destruct(checker_inductive_pi_sort_readback fuel levels graph s budget h value returned final Observed Readback Run)as[Final[Returned Bound]].
 rewrite Source in Returned;rewrite <- (source_sort_depth value count Source)in Bound;auto.
Qed.
Print Assumptions checker_inductive_pi_sort_some.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='pi_sort_tele_len')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@SORT@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerInductivePiSort.v').write_text(text)
 print('Generated original pi_sort_tele_len exact optional source sort depth.')
if __name__=='__main__':main()
