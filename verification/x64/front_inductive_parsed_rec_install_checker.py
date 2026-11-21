#!/usr/bin/env python3
"""Compose original recursor parsing with complete permanent record installation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes ScanCursorResult ScanCursorIndRec ExportC X64Words AguaL AguaLWordStoreFrame
 AguaLFrontInputList AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveScratchState AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveRecEnvironment AguaLFrontInductivePermanentOwnership AguaLFrontInductiveRecMeaning
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRecObjectLimits AguaCheckerFrontInductiveRecInstall.
Import ListNotations ScanTypes ScanCursorResult X64Words AguaL AguaLWordStoreFrame
 AguaLFrontInputList AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveScratchState AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveRecEnvironment AguaLFrontInductivePermanentOwnership AguaLFrontInductiveRecMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_parsed_rec_install names levels lists graph persistent scratch parseFuel installFuel s start t parsedWords parsed record ending returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->RecordOwned(heap s)t(W 11)->WorkReady(heap s)71->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorIndRec.scanIndRec(frontInput(heap s))start=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram parseFuel)"ind_obj"[W(Z.of_nat start);W 2;t]s=Ok(parsedWords,parsed)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram installFuel)"ind_rec"[t]parsed=Ok(returned,final)->
 exists q cv rules,returned=[q]/\locals final=locals s/\PermanentOwned(heap final)q(W 9)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ExportC.mapM(ExportC.ruleOf(ExportC.stateLk rich))(recRules record)=inr rules/\
 ExportC.cvOf(ExportC.stateLk rich)(recCV record)=inr cv/\
 PermanentRecMeaning levels(heap final)q cv
 (recNumParams record+recNumMotives record+recNumMinors record+recNumIndices record)
 (recNumParams record+recNumMotives record+recNumMinors record)rules.
Proof.
 intros Ready Owned Lists State Utf8 Size Parsed Parse Install.
 destruct(checker_inductive_rec_object_limits parseFuel s start t parsedWords parsed record ending Size Owned Lists Parsed Parse)
 as[Values[ParserLocals[Stored[Limits Preserved]]]].
 pose proof(rec_preserved_frame _ _ _ Preserved)as Frame.
 assert(ParsedReady:ParamReady(heap parsed)).
 { eapply work_ready_frame;[exact Frame|cbn;intuition discriminate|exact Ready]. }
 assert(ParsedState:TenSourceState names levels lists graph persistent scratch(heap parsed)handles nameHandles levelHandles raw).
 { eapply inductive_scratch_source_state;try exact State;try exact Frame;reflexivity. }
 assert(ParsedSize:Z.of_nat(List.length(AguaL.bytes(heap parsed)243))<wordModulus).
 { rewrite(word_store_bytes _ _ _ Frame);exact Size. }
 destruct(checker_inductive_rec_install names levels lists graph persistent scratch installFuel parsed t record returned final
 handles nameHandles levelHandles raw rich ParsedReady ParsedState Utf8 ParsedSize Stored Limits Install)
 as(q&cv&rules&Returned&Locals&FinalOwned&After&RichRules&RichCv&Meaning).
 exists q,cv,rules;split;[exact Returned|split;[rewrite Locals;exact ParserLocals|split;[exact FinalOwned|split;[exact After|split;[exact RichRules|split;assumption]]]]].
Qed.
Print Assumptions checker_inductive_parsed_rec_install.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveParsedRecInstall.v').write_text(TEXT)
 print('Generated actual recursor object parsing through full permanent rich record without supplied numeric or count bounds.')
if __name__=='__main__':main()
