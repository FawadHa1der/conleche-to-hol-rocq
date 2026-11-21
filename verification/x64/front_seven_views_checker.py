#!/usr/bin/env python3
"""Retain every old expression view through each original seven-case application."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL ScanTypes AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaExprBvarExtension AguaLArenaExprObservedEquivalent AguaLFrontTripleExprStores AguaLFrontSevenSourceState
 AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontPackedSource AguaLFrontTripleSource
 AguaCheckerSourceProgram AguaCheckerFrontBvarSeven AguaCheckerFrontSortSeven AguaCheckerFrontPackedSevenSource
 AguaCheckerFrontLetProjObserved.
Import ListNotations X64Words AguaL ScanTypes AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaExprBvarExtension AguaLArenaExprObservedEquivalent AguaLFrontTripleExprStores AguaLFrontSevenSourceState
 AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontPackedSource AguaLFrontTripleSource.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_seven_views graph fuel s i record tag index a b c returned final after:
 LineOutputWords(heap s)(LRExpr i(sevenScanRecord record))tag index a b c->
 ExprObserved graph(heap s)->TripleExprStores graph(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 ExprObserved after(heap final)->ExprViewsExtend graph after.
Proof.
 intros Payload Observed Stores Run After;destruct record as[n|u|k x y|k x y z].
 - destruct Payload as[_[Tag _]];subst tag.
   destruct(checker_apply_bvar_seven_stores graph fuel s index a b c returned final Observed Stores Run)
   as(_ & _ & _ & _ & next & value & ObservedNext & _ & Extend & Rest).
   intros h node Read;apply(observed_expr_extend next after(heap final)ObservedNext After),Extend;exact Read.
 - destruct Payload as[_[Tag _]];subst tag.
   destruct(checker_apply_sort_seven_stores graph fuel s index a b c returned final Observed Stores Run)
   as(_ & _ & _ & _ & next & key & value & getFuel & Get & ObservedNext & _ & Extend & Rest).
   intros h node Read;apply(observed_expr_extend next after(heap final)ObservedNext After),Extend;exact Read.
 - destruct(packed_source_payload k(heap s)i x y tag index a b c Payload)as[_[Tag _]];subst tag.
   destruct(checker_apply_packed_seven_stores k graph fuel s index a b c returned final Observed Stores Run)
   as(_ & _ & _ & _ & _ & next & av & bv & value & getFuel & GetA & GetB & ObservedNext & _ & Extend & Rest).
   intros h node Read;apply(observed_expr_extend next after(heap final)ObservedNext After),Extend;exact Read.
 - destruct(triple_source_payload k(heap s)i x y z tag index a b c Payload)as[_[Tag _]];subst tag.
   destruct(checker_apply_triple_stores k graph fuel s index a b c returned final Observed Stores Run)
   as(_ & _ & _ & _ & _ & _ & next & av & bv & cv & value & getFuel & Gets & ObservedNext & _ & Extend & Rest).
   intros h node Read;apply(observed_expr_extend next after(heap final)ObservedNext After),Extend;exact Read.
Qed.
Print Assumptions checker_apply_seven_views.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontSevenViews.v').write_text(TEXT)
 print('Generated original seven-case application preservation of all previously represented expression views.')
if __name__=='__main__':main()
