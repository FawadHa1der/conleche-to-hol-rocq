#!/usr/bin/env python3
"""Bind exact natural-literal arithmetic function bodies to the pinned original source."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecInvoke AguaLArenaPool AguaLArenaExprPhysical AguaLFrontNatLiteralSpan AguaLFrontNatDecSource AguaCheckerSourceProgram AguaCheckerSourcePart033 AguaCheckerFrontNatArithmetic.
Import ListNotations X64Words AguaL AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecInvoke AguaLArenaPool AguaLArenaExprPhysical AguaLFrontNatLiteralSpan AguaLFrontNatDecSource.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_nat_dec_definition:AguaCheckerSourceFn1062=exactNatDec "dec_chunk" "nat_mad".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_nat_dec_lookup:lookup AguaCheckerSourceProgram "nat_dec"=Some(exactNatDec "dec_chunk" "nat_mad").
Proof. rewrite <-checker_nat_dec_definition;vm_compute;reflexivity. Qed.
Theorem checker_nat_dec_execution fuel s start ending returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_dec"[start;ending]s=Ok(returned,final)->
 locals final=locals s /\natDecModel fuel(heap s)start ending=Some(returned,heap final).
Proof. apply nat_dec_invoke with(chunkName:="dec_chunk")(madName:="nat_mad");[exact checker_nat_dec_lookup|exact checker_dec_chunk_lookup|exact checker_nat_mad_lookup]. Qed.
Theorem checker_nat_dec_source fuel s a b value values final:
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->PoolOK(heap s)->NatLiteralSpan(heap s)a b value->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_dec"[a;b]s=Ok(values,final)->
 locals final=locals s /\exists count,values=[poolTop(heap s);count] /\exprLimbValue(exprPoolWords(heap final)(poolTop(heap s))count)=value.
Proof. apply nat_dec_source with(chunkName:="dec_chunk")(madName:="nat_mad");[exact checker_nat_dec_lookup|exact checker_dec_chunk_lookup|exact checker_nat_mad_lookup]. Qed.
Print Assumptions checker_nat_dec_source.
Print Assumptions checker_nat_dec_definition.
Print Assumptions checker_nat_dec_execution.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,fs=read_program(source)
 if next(i for i,f in enumerate(fs)if f[0]=='nat_dec')!=1062:raise ValueError('source function index changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontNatDec.v').write_text(TEXT)
 print('Generated pinned original nat_dec full checked execution theorem.')
if __name__=='__main__':main()
