#!/usr/bin/env python3
"""Give the actual prepared numeric ROM-name branch its exact source meaning."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLBceState
 AguaLArenaNameGraphExtension AguaLFrontTenSourceState AguaLFrontNameMeaning
 AguaLRomNameCode AguaLRomNameEntry AguaLRomNamePrepared AguaLRomNameBranches AguaLRomNameControl
 AguaCheckerSourceProgram AguaCheckerReservedNameNumber.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLRomNameCode AguaLRomNameEntry AguaLRomNamePrepared AguaLRomNameBranches AguaLRomNameControl.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_rom_name_number_dispatch names levels lists graph persistent scratch fuel childAfter pre next payload s start tag signal last handles nameHandles levelHandles st parent:
 TenSourceState names levels lists graph persistent scratch(heap childAfter)handles nameHandles levelHandles st->
 FrontNameMeaning(heap childAfter)pre parent->locals childAfter=locals(romNameEntered s start tag)->
 eqb tag(W 1)=false->eqb tag(W 2)=true->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(romNameDispatch "rom_put" "intern_nstr" "intern_nnum")
 (romNamePrepared childAfter[pre;next]payload)=Ok(signal,last)->
 exists value names',signal=Returned[value;add next(W 8)]/\U value<4294967296/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap last)handles nameHandles levelHandles st/\
 FrontNameMeaning(heap last)value(Syntax.NNum parent(Z.to_nat(U payload))).
Proof.
 intros Before Parent Locals NotString Number Run.
 assert(Tag:locals(romNamePrepared childAfter[pre;next]payload)1=tag)by(eapply rom_name_prepared_tag;exact Locals).
 pose proof(rom_name_dispatch_number AguaCheckerSourceProgram fuel "rom_put" "intern_nstr" "intern_nnum"
 (romNamePrepared childAfter[pre;next]payload)signal last ltac:(rewrite Tag;exact NotString)ltac:(rewrite Tag;exact Number)Run)as Branch.
 destruct(rom_name_number_step AguaCheckerSourceProgram fuel "intern_nnum"(romNamePrepared childAfter[pre;next]payload)signal last Branch)
 as[returned[after[Call[Signal[Bound Last]]]]].
 destruct(checker_reserved_name_number names levels lists graph persistent scratch fuel(romNamePrepared childAfter[pre;next]payload)
 pre payload returned after handles nameHandles levelHandles st parent Before Parent Call)
 as[Saved[value[names'[Values[Views[After Meaning]]]]]].
 subst returned signal last;exists value,names';split;[reflexivity|split;[exact Bound|split;[exact Views|exact(conj After Meaning)]]].
Qed.
Print Assumptions checker_rom_name_number_dispatch.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNameNumberDispatch.v').write_text(TEXT)
 print('Generated exact original numeric ROM-name dispatch semantics.')
if __name__=='__main__':main()
