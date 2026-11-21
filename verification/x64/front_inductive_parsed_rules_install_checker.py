#!/usr/bin/env python3
"""Compose actual rule-list parsing and complete permanent installation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend ScanTypes ScanCursorResult ScanCursorRuleList ExportC X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInputList AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveScratchState AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentRuleVector
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRuleListHydration AguaCheckerFrontInductiveRulesInstall.
Import ListNotations ScanTypes ScanCursorResult X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInputList AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveScratchState AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentRuleVector.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul.
Theorem checker_inductive_parsed_rules_install names levels lists graph persistent scratch parseFuel installFuel s start parsedWords parsed records ending returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->WorkReady(heap s)71->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorRuleList.scanRules(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram parseFuel)"ind_list"[W(Z.of_nat start);W 3]s=Ok(parsedWords,parsed)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram installFuel)"ind_rules"[hd(W 0)parsedWords;hd(W 0)(tl parsedWords)]parsed=Ok(returned,final)->
 exists lo decoded,returned=[lo;W(Z.of_nat(List.length records))]/\locals final=locals s/\
 Z.of_nat(List.length records)<4294967296/\
 U lo=U(readWord(heap s)(tier0 68)(W 0))+1/\
 PermanentOwned(heap final)lo(mul(W 11)(W(Z.of_nat(List.length records))))/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ExportC.mapM(ExportC.ruleOf(ExportC.stateLk rich))records=inr decoded/\
 List.length decoded=List.length records/\PermanentRuleVector levels(heap final)lo decoded.
Proof.
 intros Ready Scratch State Utf8 Size Parsed Parse Install.
 destruct(checker_inductive_rule_list_hydration parseFuel s start parsedWords parsed records ending Size Scratch Parsed Parse)
 as[source[Values[Base[Vector Range]]]].
 destruct(checker_inductive_rule_list_allocation parseFuel s(W(Z.of_nat start))parsedWords parsed Size Scratch Parse)
 as[ScratchAfter[Frame Rest]].
 assert(FrameBoth:WordStoreFrame[70;71]%nat(heap s)(heap parsed)).
 { constructor.
   - intros address Other;apply(word_store_arrays _ _ _ Frame);intro Member;apply Other;right;exact Member.
   - exact(word_store_sizes _ _ _ Frame).
   - exact(word_store_bytes _ _ _ Frame).
   - exact(word_store_globals _ _ _ Frame). }
 assert(ParsedReady:ParamReady(heap parsed)).
 { eapply work_ready_frame;[exact Frame|cbn;intuition discriminate|exact Ready]. }
 assert(ParsedState:TenSourceState names levels lists graph persistent scratch(heap parsed)handles nameHandles levelHandles raw).
 { eapply inductive_scratch_source_state;try exact State;try exact FrameBoth;reflexivity. }
 assert(Count:U(W(Z.of_nat(List.length records)))=Z.of_nat(List.length records)).
 { rewrite U_W;apply Z.mod_small;lia. }
 assert(OldHeader:readWord(heap parsed)(tier0 68)(W 0)=readWord(heap s)(tier0 68)(W 0)).
 { eapply work_read_frame;[exact Frame|cbn;intuition discriminate]. }
 pose proof(@invoke_locals AguaCheckerSourceProgram(exec AguaCheckerSourceProgram parseFuel)"ind_list"[W(Z.of_nat start);W 3]s parsedWords parsed Parse)as ParserLocals.
 subst parsedWords;cbn[hd tl]in Install.
 destruct(checker_inductive_rules_install names levels lists graph persistent scratch installFuel parsed source _ records handles nameHandles levelHandles raw rich returned final
 ParsedReady ParsedState Utf8 Vector Count Install)
 as(lo&decoded&Returned&Locals&Limit&Start&Header&Extension&Prefix&After&Rich&Length&Meaning).
 exists lo,decoded;split;[exact Returned|split;[rewrite Locals;exact ParserLocals|split;[rewrite <-Count;exact Limit|split;[rewrite <-OldHeader;exact Start|split;[exact(permanent_extended_owned _ _ _ _ Extension)|split;[exact After|split;[exact Rich|split;assumption]]]]]]].
Qed.
Print Assumptions checker_inductive_parsed_rules_install.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveParsedRulesInstall.v').write_text(TEXT)
 print('Generated actual rule parsing through permanent rich vector installation with derived exact count.')
if __name__=='__main__':main()
