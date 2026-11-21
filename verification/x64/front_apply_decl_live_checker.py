#!/usr/bin/env python3
"""Connect actual ordinary application to exact rich declaration and physical row values."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontUtf8Declarations AguaLFrontParamPutRoom
 AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclMetadataSource AguaLFrontDeclRoutingPayload
 AguaLFrontDeclRecordKind AguaLFrontDeclAcceptedMetadata AguaLFrontDeclRichAssembly AguaLFrontDeclSourceParts
 AguaLFrontDeclRowMeaning AguaCheckerSourceProgram AguaCheckerFrontApplyDecl AguaCheckerFrontDeclCvSource
 AguaCheckerFrontDeclBodyRecord AguaCheckerFrontDeclCvAllocation AguaLFrontDeclRowLifetime.
Import ListNotations ScanTypes X64Words AguaL AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontUtf8Declarations
 AguaLFrontParamPutRoom AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclMetadataSource
 AguaLFrontDeclRoutingPayload AguaLFrontDeclRecordKind AguaLFrontDeclAcceptedMetadata AguaLFrontDeclRichAssembly
 AguaLFrontDeclSourceParts AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_decl_live names levels lists graph persistent scratch fuel s kind n ps ty value hint height flags record returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 OrdinaryRecordKind kind record->DeclarationPayload(heap s)[ordinaryTag kind;n;ps;ty;value;hint;height;flags]record->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"apply_decl"
 [ordinaryTag kind;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 returned=[W 0]/\exists sc fields pushed declaration decoded,
 List.length fields=8%nat/\ParamReady(heap sc)/\
 TenSourceState names levels lists graph persistent scratch(heap sc)handles nameHandles levelHandles raw/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"decl_push"fields sc=Ok(pushed,final)/\
 ExportC.declOf(ExportC.stateLk rich)record=inr decoded/\decodeDeclaration declaration=Some decoded/\
 LiveDeclarationWords levels(heap sc)fields declaration.
Proof.
 intros Ready State Utf8 Size Kind Payload Run.
 destruct(checker_apply_decl_calls(Datatypes.S fuel)s(ordinaryTag kind)n ps ty value hint height flags returned final Run)
 as[cvv[sc[kv[vh[pushed[CVCall[Accepted[BodyCall[Push Returned]]]]]]]]].
 pose proof(classified_metadata kind n ps ty value hint height flags record kv Kind(proj2 Payload)Accepted)as Classified.
 destruct(declaration_source_parts(heap s)[ordinaryTag kind;n;ps;ty;value;hint;height;flags]record Payload)
 as[cvRecord[Record[Core Body]]].
 destruct Core as[Name[Params TypeRead]];cbn[nth]in Name,Params,TypeRead,Body.
 destruct(checker_decl_cv_source names levels lists graph persistent scratch fuel s n ps ty cvRecord cvv sc
 handles nameHandles levelHandles raw rich Ready State Utf8 Size Name TypeRead Params CVCall)
 as(Locals & Ready' & Prefix & State' & nh & th & base & count & cv & decodedCv & nf & lf & ef & CVValues & NameMeaning & ParamsMeaning & TypeMeaning & CvRich & DecodeCv & Count).
 destruct(checker_decl_cv_allocation fuel s n ps ty cvv sc Ready CVCall)
 as(nh' & th' & base' & count' & AllocationValues & OldHeader & NewHeader & Slice & Monotone & ParamPrefix' & Array).
 rewrite CVValues in AllocationValues;injection AllocationValues as NHandle THandle ParamBase ParamCount;subst nh' th' base' count'.
 destruct(checker_decl_body_record names levels lists graph persistent scratch(Datatypes.S fuel)sc value vh hint height record kv
 handles nameHandles levelHandles raw rich State' Utf8 Classified Body BodyCall)
 as[body[decodedBody[BodyRich BodyMeaning]]].
 destruct(classified_rich_declaration(ExportC.stateLk rich)hint height record kv cv decodedCv body decodedBody
 Classified(declaration_cv_result _ _ _ _ Record CvRich)DecodeCv BodyRich)
 as[declaration[decoded[Rich[Decode Form]]]].
 rewrite CVValues in Push;cbn[hd tl]in Push.
 split;[exact Returned|].
 exists sc,[hd(W 0)kv;nh;base;count;th;vh;hd(W 0)(tl kv);height],pushed,declaration,decoded.
 split;[reflexivity|split;[exact Ready'|split;[exact State'|split;[exact Push|split;[exact Rich|split;[exact Decode|]]]]]].
 split;[|exact Slice].
 exists cv,body;split.
 - split;[exact NameMeaning|split;[exact ParamsMeaning|exists nf,lf,ef;exact TypeMeaning]].
 - split;[apply declaration_form_slots;exact Form|exact BodyMeaning].
Qed.
Print Assumptions checker_apply_decl_live.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontApplyDeclLive.v').write_text(TEXT)
    print('Generated actual ordinary application to complete rich and physical row meaning.')
if __name__=='__main__':main()
