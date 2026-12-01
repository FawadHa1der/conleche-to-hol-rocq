#!/usr/bin/env python3
"""Give the original copy/interner string dispatch its exact source name and cursor."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLBceState AguaLArenaPool
 AguaLArenaNameGraphExtension AguaLFrontTenSourceState AguaLFrontNameMeaning
 AguaLRomNameCode AguaLRomNameEntry AguaLRomNamePrepared AguaLRomNameModel AguaLRomNameStringExecution AguaLRomNameControl
 AguaCheckerSourceProgram AguaCheckerRomPutSource AguaCheckerRomNameStringBranch.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaPool AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLRomNameCode AguaLRomNameEntry AguaLRomNamePrepared AguaLRomNameModel AguaLRomNameStringExecution AguaLRomNameControl.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_rom_name_string_dispatch names levels lists graph persistent scratch fuel childAfter pre next payload s start tag signal last handles nameHandles levelHandles st parent:
 TenSourceState names levels lists graph persistent scratch(heap childAfter)handles nameHandles levelHandles st->
 FrontNameMeaning(heap childAfter)pre parent->locals childAfter=locals(romNameEntered s start tag)->eqb tag(W 1)=true->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(romNameDispatch "rom_put" "intern_nstr" "intern_nnum")
 (romNamePrepared childAfter[pre;next]payload)=Ok(signal,last)->
 exists value names',signal=Returned[value;add(add next(W 8))payload]/\U value<4294967296/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap last)handles nameHandles levelHandles st/\
 FrontNameMeaning(heap last)value(Syntax.NStr parent(romNameBytes(bytes(heap childAfter)244)(add next(W 8))payload)).
Proof.
 intros Before Parent Locals String Run.
 assert(Tag:locals(romNamePrepared childAfter[pre;next]payload)1=tag)by(eapply rom_name_prepared_tag;exact Locals).
 pose proof(rom_name_dispatch_string AguaCheckerSourceProgram fuel "rom_put" "intern_nstr" "intern_nnum"
 (romNamePrepared childAfter[pre;next]payload)signal last ltac:(rewrite Tag;exact String)Run)as Branch.
 destruct(rom_name_string_calls AguaCheckerSourceProgram fuel "rom_put" "intern_nstr"(romNamePrepared childAfter[pre;next]payload)signal last Branch)
 as[putValues[written[returned[after[Put[Intern Finish]]]]]].
 destruct(checker_rom_put_source names levels lists graph persistent scratch fuel(romNamePrepared childAfter[pre;next]payload)
 (add next(W 8))payload putValues written handles nameHandles levelHandles st Before Put)
 as[PutValues[PutLocals Rest]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Intern)as InternLocals.
 cbn[setLocs setLoc locals Nat.eqb hd tl]in Intern;rewrite PutLocals,PutValues in Intern.
 cbn[romNamePrepared setLocs setLoc locals Nat.eqb hd tl]in Intern.
 destruct(checker_rom_name_string_branch names levels lists graph persistent scratch fuel fuel
 (romNamePrepared childAfter[pre;next]payload)pre(add next(W 8))payload putValues written returned after
 handles nameHandles levelHandles st parent Before Parent Put ltac:(rewrite PutValues;exact Intern))
 as[value[names'[Values[Views[After Meaning]]]]].
 destruct(rom_name_string_done AguaCheckerSourceProgram fuel(setLocs after[2%nat]returned)signal last Finish)as[Bound[Signal Last]].
 subst returned last;cbn[setLocs setLoc locals Nat.eqb hd tl]in Bound,Signal.
 rewrite InternLocals in Signal;cbn[setLocs setLoc locals Nat.eqb hd tl]in Signal;rewrite PutLocals in Signal.
 cbn[romNamePrepared setLocs setLoc locals Nat.eqb hd tl]in Signal.
 exists value,names';split;[exact Signal|split;[exact Bound|split;[exact Views|exact(conj After Meaning)]]].
Qed.
Print Assumptions checker_rom_name_string_dispatch.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNameStringDispatch.v').write_text(TEXT)
 print('Generated exact original string ROM-name dispatch semantics.')
if __name__=='__main__':main()
