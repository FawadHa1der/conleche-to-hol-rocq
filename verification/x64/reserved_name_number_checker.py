#!/usr/bin/env python3
"""Retain the full frontend while the original numeric-name interner extends its graph."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameGraphExtension
 AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNumberTables
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame
 AguaCheckerSourceProgram AguaCheckerNumberFind AguaCheckerNumberPush AguaCheckerNumberIntern
 AguaCheckerFrontNamePoolBounds AguaCheckerFrontNNumNonExprFrame.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameGraphExtension
 AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNumberTables
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_reserved_name_number names levels lists graph persistent scratch fuel s pre num returned final handles nameHandles levelHandles st parent:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 FrontNameMeaning(heap s)pre parent->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nnum"[pre;num]s=Ok(returned,final)->
 locals final=locals s/\exists value names',returned=[value]/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 FrontNameMeaning(heap final)value(Syntax.NNum parent(Z.to_nat(U num))).
Proof.
 intros Before Parent Run.
 pose proof Before as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct(front_number_tables names levels parent AguaCheckerSourceProgram fuel "intern_nnum" "nnum_find" "nnum_push"
 (W 134217728)(W 2281701376)s pre num returned final nameHandles(st_names st)levelHandles(st_levels st)
 Shared Parent Names Levels ltac:(split;reflexivity)checker_nnum_find_lookup checker_nnum_push_lookup checker_intern_nnum_lookup Run)
 as[Locals[value[names'[Values[Views[After[NamesAfter[LevelsAfter Meaning]]]]]]]].
 split;[exact Locals|exists value,names';split;[exact Values|split;[exact Views|split;[|exact Meaning]]]].
 eapply mixed_source_state.
 - exact Before.
 - apply nonexpr_plain_call;[exact Pool|exact(checker_nnum_nonexpr_frame fuel[pre;num]s returned final Run)].
 - exact Views.
 - intros h levelValue datum Read;exact Read.
 - exact After.
 - exact(checker_nnum_name_pool_bound fuel[pre;num]s returned final Run NameBounds).
 - exact NamesAfter.
 - exact LevelsAfter.
 - reflexivity.
Qed.
Print Assumptions checker_reserved_name_number.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedNameNumber.v').write_text(TEXT)
 print('Generated original numeric-name whole-frontend preservation.')
if __name__=='__main__':main()
