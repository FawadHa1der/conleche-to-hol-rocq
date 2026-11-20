#!/usr/bin/env python3
"""Bind packed arena preservation to actual intern_app/intern_lam/intern_forall."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaExprGraph
 AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLArenaExprPackedUpdate
 AguaLArenaPackedExprCallObserved AguaCheckerSourceProgram AguaCheckerPackedIntern AguaCheckerPackedPush AguaCheckerKeyedFind.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaExprGraph
 AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLArenaExprPackedUpdate AguaLArenaPackedExprCallObserved.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 text=HEADER
 for name,kind,c,pb,sb in [('app','PApp','CApp',1073741824,3221225472),('lam','PLam','CLam',335544320,2483027968),('forall','PForall','CForall',402653184,2550136832)]:
  text+=f'''Theorem checker_intern_{name}_arena graph fuel s a b values final:
 ExprObserved graph(heap s)->
 PairStore word ExprKind(constructorSchema {c})(packedFieldLow(constructorSchema {c}))(packedFieldHigh(constructorSchema {c}))fnvPair
 (heap s)(exprScratchOpen graph)(packedExprRows {kind}(persistentExprs graph))(packedExprRows {kind}(scratchExprs graph))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_{name}"[a;b]s=Ok(values,final)->
 (U(hd(W 0)values)<hmodulus)%Z->
 locals final=locals s /\\ exists graph' value,values=[value] /\\ ExprObserved graph'(heap final) /\\
 PairStore word ExprKind(constructorSchema {c})(packedFieldLow(constructorSchema {c}))(packedFieldHigh(constructorSchema {c}))fnvPair
 (heap final)(exprScratchOpen graph')(packedExprRows {kind}(persistentExprs graph'))(packedExprRows {kind}(scratchExprs graph')) /\\
 ExprViewsExtend graph graph' /\\ physicalExprView(heap final)value=Some(packedExprNode {kind} a b).
Proof.
 intros Observed Store Run Fit;exact(packed_expr_call_observed {kind} graph AguaCheckerSourceProgram fuel
 "intern_{name}" "{name}_find" "{name}_push"(W {pb})(W {sb})s a b values final ltac:(split;reflexivity)
 Observed Store checker_{name}_find_keyed_lookup checker_{name}_push_complete_lookup checker_intern_{name}_complete_lookup Run Fit).
Qed.
Print Assumptions checker_intern_{name}_arena.
'''
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontPackedArena.v').write_text(text)
 print('Generated three actual packed constructor arena/readback preservation proofs.')
if __name__=='__main__':main()
