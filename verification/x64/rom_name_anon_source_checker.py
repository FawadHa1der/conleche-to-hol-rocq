#!/usr/bin/env python3
"""Refine the actual original anonymous ROM-name invocation to its source name."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLBceState
 AguaLArenaNameGraphExtension AguaLFrontTenSourceState AguaLFrontNameMeaning
 AguaLRomNameCode AguaLRomNameEntry AguaLRomNameBranches AguaLRomNameControl
 AguaCheckerSourceProgram AguaCheckerRomNameDefinition AguaCheckerReservedNameAnon.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLRomNameCode AguaLRomNameEntry AguaLRomNameBranches AguaLRomNameControl.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_rom_name_anon_source names levels lists graph persistent scratch fuel s start values final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ld8(heap s)244 start=Ok(W 0)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_name"[start]s=Ok(values,final)->
 exists value names',values=[value;add start(W 1)]/\U value<4294967296/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 FrontNameMeaning(heap final)value Syntax.NAnon.
Proof.
 intros Before Tag Run.
 destruct(rom_name_entry AguaCheckerSourceProgram "rom_name" "intern_nanon" "rom_u64" "rom_put" "intern_nstr" "intern_nnum"
 fuel s start values final checker_rom_name_lookup Run)as[k[tag[signal[last[Fuel[Read[Tail[Values Final]]]]]]]].
 rewrite Tag in Read;injection Read as TagValue;subst tag.
 pose proof(rom_name_tail_zero AguaCheckerSourceProgram k "rom_name" "intern_nanon" "rom_u64" "rom_put" "intern_nstr" "intern_nnum"
 (romNameEntered s start(W 0))signal last ltac:(cbn[romNameEntered setLoc locals Nat.eqb];apply eqb_refl)Tail)as Branch.
 destruct(rom_name_anon_step AguaCheckerSourceProgram k "intern_nanon"(romNameEntered s start(W 0))signal last Branch)
 as[returned[after[Call[Signal[Bound Last]]]]].
 destruct(checker_reserved_name_anon names levels lists graph persistent scratch k(romNameEntered s start(W 0))returned after
 handles nameHandles levelHandles st Before Call)as[Locals[value[names'[Returned[Views[After Meaning]]]]]].
 subst returned signal last final;cbn[hd retVal romNameEntered setLocs setLoc locals localsInit nth Nat.eqb heap]in Values|-*.
 exists value,names';split;[exact Values|split;[exact Bound|split;[exact Views|exact(conj After Meaning)]]].
Qed.
Print Assumptions checker_rom_name_anon_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNameAnonSource.v').write_text(TEXT)
 print('Generated exact original anonymous ROM-name invocation semantics.')
if __name__=='__main__':main()
