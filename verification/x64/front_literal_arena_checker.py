#!/usr/bin/env python3
"""Certify the actual shared literal interner footprint and concrete expression readback."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProtectedWrites AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore AguaLArenaLiteralModelObserved
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerFrontNatLiteralRead AguaCheckerFrontLiteralPush AguaCheckerFrontLiteralIntern.
Import ListNotations X64Words AguaL AguaLProtectedWrites AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore AguaLArenaLiteralModelObserved
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension.
Open Scope string_scope.
Unset Implicit Arguments.
'''
TAIL=r'''Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_literal_storage_frame fuel name args s values final:literalStorageCalls name=true->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 ConstructorFrame CLit(heap s)(heap final).
Proof. apply call_store_frame with(calls:=literalStorageCalls);[discriminate|discriminate|exact checker_literal_store_program]. Qed.
Theorem checker_literal_intern_constructor_frame stringKind fuel s o l values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourceIntern stringKind)[o;l]s=Ok(values,final)->
 ConstructorFrame CLit(heap s)(heap final).
Proof. apply checker_literal_storage_frame;destruct stringKind;reflexivity. Qed.
Theorem checker_literal_intern_arena stringKind graph persistent scratch fuel s o l values final literal:
 ExprObserved graph(heap s)->LiteralGraphStore graph(heap s)persistent scratch->
 literalRawValue(literalSourceKind stringKind,poolWords(heap s)o l)=Some literal->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourceIntern stringKind)[o;l]s=Ok(values,final)->
 (U(hd(W 0)values)<hmodulus)%Z->
 ConstructorFrame CLit(heap s)(heap final) /\locals final=locals s /\
 exists graph' persistent' scratch' value,values=[value] /\ExprObserved graph'(heap final) /\
 LiteralGraphStore graph'(heap final)persistent' scratch' /\ExprViewsExtend graph graph' /\
 physicalExprView(heap final)value=Some(NodeLit literal).
Proof.
 intros Observed Store Literal Run Fit;pose proof(checker_literal_intern_constructor_frame stringKind fuel s o l values final Run)as Frame.
 destruct(checker_literal_intern_storage stringKind fuel s o l(exprScratchOpen graph)persistent scratch values final
 (literal_graph_raw _ _ _ _ Store)Run)as[Locals[value[Values Post]]].
 rewrite Values in Fit;cbn[hd]in Fit.
 destruct(literal_model_observed graph(heap s)(heap final)persistent scratch(literalSourceKind stringKind,poolWords(heap s)o l)(W 0)literal value
 Store Observed Frame Fit Literal Post)as[graph'[persistent'[scratch'[Observed'[Store'[Extend View]]]]]].
 split;[exact Frame|split;[exact Locals|exists graph',persistent',scratch',value;auto]].
Qed.
Print Assumptions checker_literal_store_program.
Print Assumptions checker_literal_intern_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 names=['intern_lit','intern_lit_str','lit_push','lit_push_str','lit_find','lit_find_str','lit_match','lit_match_str','lit_hash','limbs_eq']
 text=HEADER+'Definition literalStorageCalls name:='+'||'.join(f'String.eqb name "{n}"'for n in names)+'.\n'
 text+='Theorem checker_literal_store_program:StoreProgram 2 3(W 2)literalStorageCalls AguaCheckerSourceProgram.\nProof.\n intros name fd Allowed Lookup;unfold literalStorageCalls in Allowed;rewrite !orb_true_iff in Allowed.\n'
 pattern='Allowed'
 for _ in names[1:]:pattern='['+pattern+'|Allowed]'
 text+=' destruct Allowed as'+pattern+';apply String.eqb_eq in Allowed;subst name.\n'
 for n in names:text+=f' - rewrite checker_{n}_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.\n'
 text+='Qed.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralArena.v').write_text(text+TAIL)
 print('Generated exact literal callee-closed footprint and physical expression readback.')
if __name__=='__main__':main()
