#!/usr/bin/env python3
"""Compose actual complete block hydration with permanent recursor installation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes ScanCursorResult ScanCursorIndDecl ExportC X64Words AguaL AguaLWordStoreFrame
 AguaLFrontInputList AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveScratchState AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveBlockReadback AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits
 AguaLFrontInductivePermanentOwnership AguaLFrontInductiveRecMeaning
 AguaCheckerSourceProgram AguaCheckerFrontInductiveFieldsLimits AguaCheckerFrontInductiveRecInstall.
Import ListNotations ScanTypes ScanCursorResult X64Words AguaL AguaLWordStoreFrame
 AguaLFrontInputList AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveScratchState AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveBlockReadback AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits
 AguaLFrontInductivePermanentOwnership AguaLFrontInductiveRecMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_fields_rec_install names levels lists graph persistent scratch parseFuel installFuel s start parsedWords parsed types ctors recs ending index record returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->WorkSmall(heap s)70->WorkSmall(heap s)71->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorIndDecl.scanIndDecl(frontInput(heap s))start=Success(DRInd types ctors recs)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram parseFuel)"ind_fields"[W(Z.of_nat start)]s=Ok(parsedWords,parsed)->
 nth_error recs index=Some record->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram installFuel)"ind_rec"[recAddress(nth 4 parsedWords(W 0))index]parsed=Ok(returned,final)->
 exists q cv rules,returned=[q]/\locals final=locals s/\PermanentOwned(heap final)q(W 9)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ExportC.mapM(ExportC.ruleOf(ExportC.stateLk rich))(recRules record)=inr rules/\
 ExportC.cvOf(ExportC.stateLk rich)(recCV record)=inr cv/\
 PermanentRecMeaning levels(heap final)q cv
 (recNumParams record+recNumMotives record+recNumMinors record+recNumIndices record)
 (recNumParams record+recNumMotives record+recNumMinors record)rules.
Proof.
 intros Ready Small70 Small71 State Utf8 Size Parsed Fields Found Install.
 destruct(checker_inductive_fields_limits parseFuel s start parsedWords parsed types ctors recs ending Size Small70 Small71 Parsed Fields)
 as[ParserLocals[Arguments[Limits Frame]]].
 destruct Arguments as(tp&cp&rp&Words&Types&Ctors&Recs&TypeCount&CtorCount&RecCount).
 subst parsedWords;cbn[nth]in Install.
 assert(ParsedReady:ParamReady(heap parsed)).
 { apply(work_ready_frame [70;71]%nat(heap s)(heap parsed)68 Frame);[cbn;intuition discriminate|exact Ready]. }
 assert(ParsedState:TenSourceState names levels lists graph persistent scratch(heap parsed)handles nameHandles levelHandles raw).
 { eapply inductive_scratch_source_state;try exact State;try exact Frame;reflexivity. }
 assert(ParsedSize:Z.of_nat(List.length(AguaL.bytes(heap parsed)243))<wordModulus).
 { rewrite(word_store_bytes _ _ _ Frame);exact Size. }
 assert(RecordLimits:RecLimits record).
 { apply Forall_forall with(x:=record)in Limits;[exact Limits|eapply nth_error_In;exact Found]. }
 destruct(checker_inductive_rec_install names levels lists graph persistent scratch installFuel parsed(recAddress rp index)record returned final
 handles nameHandles levelHandles raw rich ParsedReady ParsedState Utf8 ParsedSize(proj2(Recs index record Found))RecordLimits Install)
 as(q&cv&rules&Returned&Locals&Owned&After&RichRules&RichCv&Meaning).
 exists q,cv,rules;split;[exact Returned|split;[rewrite Locals;exact ParserLocals|split;[exact Owned|split;[exact After|split;[exact RichRules|split;assumption]]]]].
Qed.
Print Assumptions checker_inductive_fields_rec_install.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveFieldsRecInstall.v').write_text(TEXT)
 print('Generated complete original ind_fields to selected permanent recursor without supplied metadata or bound invariants.')
if __name__=='__main__':main()
