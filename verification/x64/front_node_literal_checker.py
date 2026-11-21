#!/usr/bin/env python3
"""Bind exact node_lit/node_lit_str control and natural-literal source semantics."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLArenaHandle AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaLiteralRawPhysical AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLFrontNodeLiteralCode AguaLFrontNodeLiteralRun AguaLFrontNodeLiteralAccepted AguaLFrontNatLiteralSpan AguaLFrontNatDecSource AguaLFrontNatDecFrame
 AguaLFrontStringWriteFrame AguaLFrontStringExprObserved AguaLFrontLiteralStoreFrame
 AguaCheckerSourceProgram AguaCheckerSourcePart037 AguaCheckerFrontNatDec AguaCheckerFrontLiteralPool AguaCheckerFrontLiteralArena.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLArenaHandle AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaLiteralRawPhysical AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLFrontNodeLiteralCode AguaLFrontNodeLiteralRun AguaLFrontNodeLiteralAccepted AguaLFrontNatLiteralSpan AguaLFrontNatDecSource AguaLFrontNatDecFrame
 AguaLFrontStringWriteFrame AguaLFrontStringExprObserved AguaLFrontLiteralStoreFrame.
Open Scope string_scope.
Unset Implicit Arguments.
'''
TAIL=r'''Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_node_lit_run fuel s a b:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"node_lit"[a;b]s=
 nodeLiteralRun false AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_dec" "intern_lit"a b s.
Proof. apply node_literal_run;exact checker_node_lit_lookup. Qed.
Theorem checker_node_lit_str_run fuel s a b:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"node_lit_str"[a;b]s=
 nodeLiteralRun true AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc" "intern_lit_str"a b s.
Proof. apply node_literal_run;exact checker_node_lit_str_lookup. Qed.
Theorem checker_node_lit_arena graph persistent scratch fuel s a b natural values final:
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->PoolOK(heap s)->LiteralPoolBounded(heap s)->
 ExprObserved graph(heap s)->LiteralGraphStore graph(heap s)persistent scratch->NatLiteralSpan(heap s)a b natural->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"node_lit"[a;b]s=Ok(values,final)->
 (U(hd(W 0)values)<hmodulus)%Z->
 locals final=locals s /\exists graph' persistent' scratch' value,
 values=[value] /\ExprObserved graph'(heap final) /\LiteralGraphStore graph'(heap final)persistent' scratch' /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(NodeLit(ExprNat natural)) /\
 exists written,StringWriteFrame(heap s)written /\PoolPrefixAgree(heap s)written(poolTop(heap s)) /\ConstructorFrame CLit written(heap final).
Proof.
 intros Size Pool Bounds Observed Store Span Run Fit.
 destruct(node_literal_accepted false AguaCheckerSourceProgram fuel "node_lit" "nat_dec" "intern_lit"s a b values final checker_node_lit_lookup Run)
 as[_[putValues[written[returned[Put[Offset[Count[Intern Values]]]]]]]].
 destruct(checker_nat_dec_source fuel s a b natural putValues written Size Pool Span Put)as[WrittenLocals[count[PutValues Meaning]]].
 pose proof(proj2(checker_nat_dec_execution fuel s a b putValues written Put))as Model.
 pose proof(nat_dec_model_frame fuel(heap s)a b putValues(heap written)Model)as Write.
 destruct(checker_nat_dec_pool fuel s a b putValues written Pool Put)as[PoolAfter[Prefix Rest]].
 rewrite PutValues in Intern;cbn[hd tl]in Intern.
 assert(AfterStore:LiteralGraphStore graph(heap written)persistent scratch).
 { exact(literal_graph_pool_frame graph(heap s)(heap written)persistent scratch Write Prefix Bounds Store). }
 assert(AfterObserved:ExprObserved graph(heap written)).
 { exact(string_expr_observed graph(heap s)(heap written)Write Prefix Bounds Observed). }
 assert(Literal:literalRawValue(W 0,poolWords(heap written)(poolTop(heap s))count)=Some(ExprNat natural)).
 { change(Some(ExprNat(exprLimbValue(poolWords(heap written)(poolTop(heap s))count)))=Some(ExprNat natural)).
   rewrite expr_pool_words_equal,Meaning;reflexivity. }
 assert(InternFit:(U(hd(W 0)returned)<hmodulus)%Z)by(rewrite Values in Fit;exact Fit).
 destruct(checker_literal_intern_arena false graph persistent scratch fuel written(poolTop(heap s))count returned final(ExprNat natural)
 AfterObserved AfterStore Literal Intern InternFit)as(Frame & Locals & graph' & persistent' & scratch' & value & Returned & Observed' & Store' & Extend & View).
 split;[rewrite Locals;exact WrittenLocals|exists graph',persistent',scratch',value].
 rewrite Returned in Values;cbn[hd]in Values;repeat first[assumption|split];exists(heap written);auto.
Qed.
Print Assumptions checker_node_lit_run.
Print Assumptions checker_node_lit_str_run.
Print Assumptions checker_node_lit_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,fs=read_program(source);text=HEADER
 for name,kind,put,intern in [('node_lit','false','nat_dec','intern_lit'),('node_lit_str','true','str_put_esc','intern_lit_str')]:
  i=next(i for i,f in enumerate(fs)if f[0]==name);body=f'exactNodeLiteral {kind} "{put}" "{intern}"'
  text+=f'Theorem checker_{name}_definition:AguaCheckerSourceFn{i:04d}={body}.\nProof. vm_compute;reflexivity. Qed.\n'
  text+=f'Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({body}).\nProof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.\n'
  text+=f'Print Assumptions checker_{name}_definition.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontNodeLiteral.v').write_text(text+TAIL)
 print('Generated exact literal node source control and full quoted-natural physical value composition.')
if __name__=='__main__':main()
