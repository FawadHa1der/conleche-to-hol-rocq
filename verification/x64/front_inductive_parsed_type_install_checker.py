#!/usr/bin/env python3
"""Compose actual ind_fields hydration with original permanent type installation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes ScanCursorResult ScanCursorIndDecl ExportC X64Words AguaL AguaLWordStoreFrame
 AguaLFrontInputList AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveScratchState AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveBlockReadback AguaLFrontInductiveTypeVector AguaLFrontInductivePermanentOwnership AguaLFrontInductiveTypeTail
 AguaCheckerSourceProgram AguaCheckerFrontInductiveFieldsHydration AguaCheckerFrontInductiveTypeInstall.
Import ListNotations ScanTypes ScanCursorResult X64Words AguaL AguaLWordStoreFrame
 AguaLFrontInputList AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveScratchState AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveBlockReadback AguaLFrontInductiveTypeVector AguaLFrontInductivePermanentOwnership AguaLFrontInductiveTypeTail.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_parsed_type_install names levels lists graph persistent scratch parseFuel installFuel s start parsedWords parsed types ctors recs ending index record returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->WorkSmall(heap s)70->WorkSmall(heap s)71->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorIndDecl.scanIndDecl(frontInput(heap s))start=Success(DRInd types ctors recs)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram parseFuel)"ind_fields"[W(Z.of_nat start)]s=Ok(parsedWords,parsed)->
 nth_error types index=Some record->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram installFuel)"ind_type"[typeAddress(hd(W 0)parsedWords)index]parsed=Ok(returned,final)->
 exists q decoded,returned=[q]/\locals final=locals s/\PermanentOwned(heap final)q(W 20)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ExportC.cvOf(ExportC.stateLk rich)(typeCV record)=inr decoded/\PermanentTypeMeaning levels(heap final)q decoded.
Proof.
 intros Ready Small70 Small71 State Utf8 Size Parsed Fields Found Install.
 destruct(checker_inductive_fields_hydration parseFuel s start parsedWords parsed types ctors recs ending Size Small70 Small71 Parsed Fields)
 as[ParserLocals[Arguments Frame]].
 destruct Arguments as(tp&cp&rp&Words&Types&Ctors&Recs&TypeCount&CtorCount&RecCount).
 subst parsedWords;cbn[hd]in Install.
 assert(ParsedReady:ParamReady(heap parsed)).
 { apply(work_ready_frame [70;71]%nat(heap s)(heap parsed)68 Frame);[cbn;intuition discriminate|exact Ready]. }
 assert(ParsedState:TenSourceState names levels lists graph persistent scratch(heap parsed)handles nameHandles levelHandles raw).
 { eapply inductive_scratch_source_state;try exact State;try exact Frame;reflexivity. }
 assert(ParsedSize:Z.of_nat(List.length(AguaL.bytes(heap parsed)243))<wordModulus).
 { rewrite(word_store_bytes _ _ _ Frame);exact Size. }
 destruct(checker_inductive_type_install names levels lists graph persistent scratch installFuel parsed(typeAddress tp index)record returned final
 handles nameHandles levelHandles raw rich ParsedReady ParsedState Utf8 ParsedSize(proj2(Types index record Found))Install)
 as(q&decoded&Returned&Locals&Owned&After&Rich&Meaning).
 exists q,decoded;split;[exact Returned|split;[rewrite Locals;exact ParserLocals|split;[exact Owned|split;[exact After|split;assumption]]]].
Qed.
Print Assumptions checker_inductive_parsed_type_install.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveParsedTypeInstall.v').write_text(TEXT)
 print('Generated actual block hydration through full permanent type source-record installation.')
if __name__=='__main__':main()
