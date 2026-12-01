#!/usr/bin/env python3
"""Retain the full frontend through the original bounded string-name interner."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameGraphExtension
 AguaLArenaNameMemorySyntax AguaLArenaNameSyntax AguaLArenaStringInvokePool AguaLArenaNamePoolBytes AguaLArenaPool
 AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontStringTables
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame
 AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerStringFind AguaCheckerStringPush AguaCheckerStringIntern
 AguaCheckerFrontNStrNonExprFrame.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameGraphExtension
 AguaLArenaNameMemorySyntax AguaLArenaNameSyntax AguaLArenaStringInvokePool AguaLArenaNamePoolBytes AguaLArenaPool
 AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontStringTables
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_reserved_name_string names levels lists graph persistent scratch fuel s pre offset count returned final handles nameHandles levelHandles st parent:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 FrontNameMeaning(heap s)pre parent->U offset+U count<=U(poolTop(heap s))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nstr"[pre;offset;count]s=Ok(returned,final)->
 locals final=locals s/\exists value names',returned=[value]/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 FrontNameMeaning(heap final)value(Syntax.NStr parent(namePoolBytes(heap s)offset count)).
Proof.
 intros Before Parent Range Run.
 pose proof Before as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct(front_string_tables names levels parent AguaCheckerSourceProgram fuel "intern_nstr" "lit_hash" "nstr_find" "nstr_match" "limbs_eq" "nstr_push"
 (W 67108864)(W 2214592512)s pre offset count returned final nameHandles(st_names st)levelHandles(st_levels st)
 Shared Parent Names Levels ltac:(split;reflexivity)checker_lit_hash_lookup checker_limbs_eq_lookup checker_nstr_match_lookup checker_nstr_find_lookup checker_nstr_push_lookup checker_intern_nstr_lookup Run)
 as[Locals[value[names'[Values[Views[After[NamesAfter[LevelsAfter Meaning]]]]]]]].
 destruct Parent as[parentFuel ParentRead].
 pose proof(name_memory_syntax_sound names(heap s)parentFuel pre parent(state_names _ _ _ Shared)ParentRead)as ParentD.
 destruct(string_invoke_pool names(syntaxToName parent)AguaCheckerSourceProgram fuel "intern_nstr" "lit_hash" "nstr_find" "nstr_match" "limbs_eq" "nstr_push"
 (W 67108864)(W 2214592512)s pre offset count returned final(state_names _ _ _ Shared)NameBounds Range ParentD ltac:(split;reflexivity)
 checker_lit_hash_lookup checker_limbs_eq_lookup checker_nstr_match_lookup checker_nstr_find_lookup checker_nstr_push_lookup checker_intern_nstr_lookup Run)
 as[_[other[Other BoundsAfter]]].
 split;[exact Locals|exists value,names';split;[exact Values|split;[exact Views|split;[|exact Meaning]]]].
 eapply mixed_source_state.
 - exact Before.
 - apply nonexpr_plain_call;[exact Pool|exact(checker_nstr_nonexpr_frame fuel[pre;offset;count]s returned final Run)].
 - exact Views.
 - intros h levelValue datum Read;exact Read.
 - exact After.
 - exact BoundsAfter.
 - exact NamesAfter.
 - exact LevelsAfter.
 - reflexivity.
Qed.
Print Assumptions checker_reserved_name_string.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedNameString.v').write_text(TEXT)
 print('Generated original string-name whole-frontend preservation.')
if __name__=='__main__':main()
