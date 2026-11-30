#!/usr/bin/env python3
"""Refine original per-record installation to full source ConstantInfo meanings."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words AguaL AguaLArenaMemory
 AguaLFrontParamPutRoom AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentAppend
 AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallSource
 AguaCheckerSourceProgram AguaCheckerFrontInductiveTypeInstallAppend AguaCheckerFrontInductiveCtorInstallAppend AguaCheckerFrontInductiveRecInstallAppend
 AguaCheckerFrontInductiveTypeAbove AguaCheckerFrontInductiveCtorAbove AguaCheckerFrontInductiveRecAbove.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentAppend
 AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.

Theorem checker_inductive_type_installed_meaning names levels lists graph persistent scratch fuel s t record lower returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->TypeStored(heap s)t record->
 lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_type"[t]s=Ok(returned,final)->
 exists q info,returned=[q]/\locals final=locals s/\U q=U(readWord(heap s)(tier0 68)(W 0))+1/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 typeInfoOf(ExportC.stateLk rich)record=inr info/\PermanentIndInfo levels(heap final)lower q info/\PermanentAppended(heap s)(heap final).
Proof.
 intros Ready State Utf8 Size Stored Lower Run.
 destruct(checker_inductive_type_install_append names levels lists graph persistent scratch fuel s t record returned final handles nameHandles levelHandles raw rich Ready State Utf8 Size Stored Run)
 as(q&cv&Returned&Locals&Owned&After&Source&Meaning&Appended).
 destruct(checker_inductive_type_allocated_above fuel s t returned final Ready Run)as(q'&Returned'&Fresh&Above).
 rewrite Returned in Returned';injection Returned' as Same;subst q'.
 exists q,(CIInd cv defaultCaps);split;[exact Returned|split;[exact Locals|split;[exact Fresh|split;[exact After|]]]].
 split.
 - unfold typeInfoOf;rewrite Source;reflexivity.
 - split;[|exact Appended].
   apply permanent_info_weaken with(upper:=U q);[lia|].
   split;[lia|];cbn[PermanentIndInfo].
 split;[reflexivity|].
   split;[exact Owned|split;[exact Meaning|exact Above]].
Qed.

Theorem checker_inductive_ctor_installed_meaning names levels lists graph persistent scratch fuel s t record lower returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->CtorStored(heap s)t record->
 lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_ctor"[t]s=Ok(returned,final)->
 exists q info,returned=[q]/\locals final=locals s/\U q=U(readWord(heap s)(tier0 68)(W 0))+1/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ctorInfoOf(ExportC.stateLk rich)record=inr info/\PermanentIndInfo levels(heap final)lower q info/\PermanentAppended(heap s)(heap final).
Proof.
 intros Ready State Utf8 Size Stored Lower Run.
 destruct(checker_inductive_ctor_install_append names levels lists graph persistent scratch fuel s t record returned final handles nameHandles levelHandles raw rich Ready State Utf8 Size Stored Run)
 as(q&cv&Returned&Locals&Owned&After&Source&Meaning&Appended).
 destruct(checker_inductive_ctor_allocated_above fuel s t returned final Ready Run)as(q'&Returned'&Fresh&Above).
 rewrite Returned in Returned';injection Returned' as Same;subst q'.
 exists q,(CICtor cv(ctorNumParams record)(ctorNumFields record));split;[exact Returned|split;[exact Locals|split;[exact Fresh|split;[exact After|]]]].
 split.
 - unfold ctorInfoOf;rewrite Source;reflexivity.
 - split;[|exact Appended].
   apply permanent_info_weaken with(upper:=U q);[lia|].
   split;[lia|];cbn[PermanentIndInfo].
 split;[exact Owned|split;[exact Meaning|exact Above]].
Qed.

Theorem checker_inductive_rec_installed_meaning names levels lists graph persistent scratch fuel s t record lower returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecStored(heap s)t record->RecLimits record->
 lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_rec"[t]s=Ok(returned,final)->
 exists q info,returned=[q]/\locals final=locals s/\U q=U(readWord(heap s)(tier0 68)(W 0))+1/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 recInfoOf(ExportC.stateLk rich)record=inr info/\PermanentIndInfo levels(heap final)lower q info/\PermanentAppended(heap s)(heap final).
Proof.
 intros Ready State Utf8 Size Stored Limits Lower Run.
 destruct(checker_inductive_rec_install_append names levels lists graph persistent scratch fuel s t record returned final handles nameHandles levelHandles raw rich Ready State Utf8 Size Stored Limits Run)
 as(q&cv&rules&Returned&Locals&Owned&After&Rules&Source&Meaning&Appended).
 destruct(checker_inductive_rec_allocated_above names levels lists graph persistent scratch fuel s t record returned final handles nameHandles levelHandles raw rich Ready State Utf8 Size Stored Limits Run)as(q'&Returned'&Fresh&Above).
 rewrite Returned in Returned';injection Returned' as Same;subst q'.
 exists q,(CIRec cv(recNumParams record+recNumMotives record+recNumMinors record+recNumIndices record)(recNumParams record+recNumMotives record+recNumMinors record)rules);split;[exact Returned|split;[exact Locals|split;[exact Fresh|split;[exact After|]]]].
 split.
 - unfold recInfoOf;rewrite Rules;cbn[ExportC.bind];rewrite Source;reflexivity.
 - split;[|exact Appended].
   apply permanent_info_weaken with(upper:=U q);[lia|].
   split;[lia|];cbn[PermanentIndInfo].
 split;[exact Owned|split;[exact Meaning|exact Above]].
Qed.

Print Assumptions checker_inductive_type_installed_meaning.
Print Assumptions checker_inductive_ctor_installed_meaning.
Print Assumptions checker_inductive_rec_installed_meaning.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveInstallMeaning.v').write_text(TEXT)
 print('Generated complete source ConstantInfo meanings for the three original record installers.')
if __name__=='__main__':main()
