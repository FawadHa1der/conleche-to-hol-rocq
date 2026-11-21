#!/usr/bin/env python3
"""Compose actual quoted-string source decoding through original node_lit_str."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLArenaNamePoolBytes AguaLArenaHandle AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaLiteralRawPhysical AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLFrontNodeLiteralAccepted AguaLFrontSourceStringPayload AguaLFrontSourceStringSpanDecoded
 AguaLFrontStringWriteFrame AguaLFrontStringExprObserved AguaLFrontLiteralStoreFrame
 AguaCheckerSourceProgram AguaCheckerFrontNodeLiteral AguaCheckerFrontStringSource AguaCheckerFrontStringFrame AguaCheckerFrontLiteralArena Scan.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLArenaNamePoolBytes AguaLArenaHandle AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaLiteralRawPhysical AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLFrontNodeLiteralAccepted AguaLFrontSourceStringPayload AguaLFrontSourceStringSpanDecoded
 AguaLFrontStringWriteFrame AguaLFrontStringExprObserved AguaLFrontLiteralStoreFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_node_lit_str_arena graph persistent scratch fuel s a b text values final:
 (Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus)%Z->PoolOK(heap s)->LiteralPoolBounded(heap s)->
 ExprObserved graph(heap s)->LiteralGraphStore graph(heap s)persistent scratch->StringSpan(heap s)a b text->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"node_lit_str"[a;b]s=Ok(values,final)->
 (U(hd(W 0)values)<hmodulus)%Z->
 locals final=locals s /\Scan.validUTF8 text=true /\exists graph' persistent' scratch' value,
 values=[value] /\ExprObserved graph'(heap final) /\LiteralGraphStore graph'(heap final)persistent' scratch' /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(NodeLit(ExprString text)) /\
 exists written,StringWriteFrame(heap s)written /\PoolPrefixAgree(heap s)written(poolTop(heap s)) /\ConstructorFrame CLit written(heap final).
Proof.
 intros Size Pool Bounds Observed Store Span Run Fit.
 destruct(node_literal_accepted true AguaCheckerSourceProgram fuel "node_lit_str" "str_put_esc" "intern_lit_str"s a b values final checker_node_lit_str_lookup Run)
 as[_[putValues[written[returned[Put[Offset[Count[Intern Values]]]]]]]].
 destruct(string_span_decoded(heap s)a b text Size Span)as[Decoded Valid].
 destruct(checker_str_put_source_output fuel s a b putValues written Pool Put)
 as[count[output[PutValues[Decoded'[Length[Meaning[PoolAfter Prefix]]]]]]].
 rewrite Decoded in Decoded';injection Decoded' as Same;subst output.
 destruct(checker_str_put_escape_frame fuel s a b putValues written Put)as[WrittenLocals Write].
 rewrite PutValues in Intern;cbn[hd tl]in Intern.
 assert(AfterStore:LiteralGraphStore graph(heap written)persistent scratch).
 { exact(literal_graph_pool_frame graph(heap s)(heap written)persistent scratch Write Prefix Bounds Store). }
 assert(AfterObserved:ExprObserved graph(heap written)).
 { exact(string_expr_observed graph(heap s)(heap written)Write Prefix Bounds Observed). }
 assert(Literal:literalRawValue(W 1,poolWords(heap written)(poolTop(heap s))count)=Some(ExprString text)).
 { change(Some(ExprString(map natWord(poolWords(heap written)(poolTop(heap s))count)))=Some(ExprString text)).
   rewrite <-name_pool_bytes_words,Meaning;reflexivity. }
 assert(InternFit:(U(hd(W 0)returned)<hmodulus)%Z)by(rewrite Values in Fit;exact Fit).
 destruct(checker_literal_intern_arena true graph persistent scratch fuel written(poolTop(heap s))count returned final(ExprString text)
 AfterObserved AfterStore Literal Intern InternFit)as(Frame & Locals & graph' & persistent' & scratch' & value & Returned & Observed' & Store' & Extend & View).
 split;[rewrite Locals;exact WrittenLocals|split;[exact Valid|exists graph',persistent',scratch',value]].
 rewrite Returned in Values;cbn[hd]in Values;repeat first[assumption|split];exists(heap written);auto.
Qed.
Print Assumptions checker_node_lit_str_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontNodeStringLiteral.v').write_text(TEXT)
 print('Generated actual quoted-string source through original node_lit_str to physical expression value.')
if __name__=='__main__':main()
