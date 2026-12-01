#!/usr/bin/env python3
"""Bind suffix-selection execution, count bounds and physical lifetime to original prep_rest."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='prep_rest')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontLowArrayFrame AguaLPrepRest AguaLPrepRestBounds AguaLPrepRestFrame
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontLowArrayFrame AguaLPrepRest AguaLPrepRestBounds AguaLPrepRestFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_prep_rest_definition:AguaCheckerSourceFn{index:04d}=exactPrepRest "prep_rest".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prep_rest_lookup:lookup AguaCheckerSourceProgram "prep_rest"=Some(exactPrepRest "prep_rest").
Proof. rewrite <-checker_prep_rest_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W prepRestResult.
Theorem checker_prep_rest fuel s count out used next index values final:
 U index<=U count->U next<=U index->U out+U count<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_rest"[count;out;used;next;index]s=Ok(values,final)->
 exists emitted,
 values=[emitted]/\\U next<=U emitted<=U count/\\
 LowArrayFrame(heap s)(heap final)/\\
 (forall address,(U address<U out+U next\\/U out+U count<=U address)->readWord(heap final)(tier0 200)address=readWord(heap s)(tier0 200)address)/\\
 (forall a,List.length(words(heap final)a)=List.length(words(heap s)a))/\\
 (forall a,bytes(heap final)a=bytes(heap s)a)/\\
 (emitted,heap final)=prepRestResult(Z.to_nat(U count-U index))(heap s)out used next index.
Proof.
 intros Index Next Small Run.
 destruct(prep_rest_execution AguaCheckerSourceProgram fuel "prep_rest" count out used next index s values final checker_prep_rest_lookup Run)
 as[Values Final];subst final;cbn[heap].
 assert(Count:U index+Z.of_nat(Z.to_nat(U count-U index))=U count)by(rewrite Z2Nat.id by lia;lia).
 exists(fst(prepRestResult(Z.to_nat(U count-U index))(heap s)out used next index)).
 split;[exact Values|split].
 - pose proof(prep_rest_bounds(Z.to_nat(U count-U index))(heap s)out used next index ltac:(rewrite Count;exact(proj2(U_range count)))Next)as Bound.
   rewrite Count in Bound;exact Bound.
 - split;[apply prep_rest_low_arrays|split].
   + intros address Outside;apply prep_rest_outside;try exact Next.
     * replace(U out+U index+Z.of_nat(Z.to_nat(U count-U index)))with(U out+U count)by lia;exact Small.
     * replace(U out+U index+Z.of_nat(Z.to_nat(U count-U index)))with(U out+U count)by lia;exact Outside.
   + split;[intro a;apply prep_rest_sizes|split;[intro a;apply prep_rest_bytes|symmetry;apply surjective_pairing]].
Qed.
Print Assumptions checker_prep_rest.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepRest.v').write_text(text)
 print('Generated actual preparation suffix selection, counter bound and lifetime.')
if __name__=='__main__':main()
