#!/usr/bin/env python3
"""Connect actual ordinary application, final physical declaration and rich frontend state."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontUtf8Declarations AguaLFrontParamPutRoom
 AguaLFrontDeclCoreFields AguaLFrontDeclMetadataSource AguaLFrontDeclRoutingPayload AguaLFrontDeclRecordKind
 AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState
 AguaCheckerSourceProgram AguaCheckerFrontApplyDeclLive AguaCheckerFrontDeclPushLive.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontUtf8Declarations
 AguaLFrontParamPutRoom AguaLFrontDeclCoreFields AguaLFrontDeclMetadataSource AguaLFrontDeclRoutingPayload
 AguaLFrontDeclRecordKind AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_decl_live_complete names levels lists graph persistent scratch fuel s kind n ps ty value hint height flags record returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 OrdinaryRecordKind kind record->DeclarationPayload(heap s)[ordinaryTag kind;n;ps;ty;value;hint;height;flags]record->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"apply_decl"
 [ordinaryTag kind;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 returned=[W 0]/\ParamReady(heap final)/\exists declaration decoded index,
 ExportC.applyLine rich(LRDecl record)=inr(appendDeclaration rich decoded)/\
 Utf8State(appendDeclaration raw declaration)(appendDeclaration rich decoded)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles(appendDeclaration raw declaration)/\
 U index<1152921504606846976/\readWord(heap final)(tier0 67)(W 0)=add index(W 1)/\
 LiveDeclarationRow levels(heap final)index declaration.
Proof.
 intros Ready State Utf8 Size Kind Payload Run.
 destruct(checker_apply_decl_live names levels lists graph persistent scratch fuel s kind n ps ty value hint height flags record returned final
 handles nameHandles levelHandles raw rich Ready State Utf8 Size Kind Payload Run)
 as[Returned[sc[fields[pushed[declaration[decoded[Length[Ready'[State'[Push[Rich[Decode Meaning]]]]]]]]]]]].
 destruct(checker_decl_push_live names levels lists graph persistent scratch(Datatypes.S fuel)sc fields pushed final declaration
 handles nameHandles levelHandles raw Length Ready' State' Meaning Push)
 as[Locals[ReadyFinal[StateFinal[index[Count[Small[Header[Row Old]]]]]]]].
 split;[exact Returned|split;[exact ReadyFinal|exists declaration,decoded,index]].
 split;[apply append_declaration_rich;exact Rich|split].
 - apply append_declaration_utf8;assumption.
 - split;[apply ten_source_declaration_append;exact StateFinal|split;[exact Small|split;[exact Header|exact Row]]].
Qed.
Print Assumptions checker_apply_decl_live_complete.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontApplyDeclLiveComplete.v').write_text(TEXT)
    print('Generated actual ordinary application to final physical declaration and rich frontend state.')
if __name__=='__main__':main()
