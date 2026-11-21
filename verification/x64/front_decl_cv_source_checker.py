#!/usr/bin/env python3
"""Connect actual declaration constant-value loading to rich ExportC and physical decoding."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaFullExprMemory AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds
 AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamPutValues
 AguaLFrontUtf8State AguaLFrontUtf8Declarations AguaLFrontRichConstant
 AguaCheckerSourceProgram AguaCheckerFrontDeclCv AguaCheckerFrontParamPointer
 AguaCheckerFrontIdDecoding AguaCheckerFrontExpression AguaCheckerFrontSparseRead.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaFullExprMemory AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds
 AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamPutValues
 AguaLFrontUtf8State AguaLFrontUtf8Declarations AguaLFrontRichConstant.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_decl_cv_source names levels lists graph persistent scratch fuel s n ps ty record returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->NaturalValue n(cvName record)->NaturalValue ty(cvType record)->
 ListPointer(heap s)ps(cvLevelParams record)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"decl_cv"[n;ps;ty]s=Ok(returned,final)->
 locals final=locals s /\ParamReady(heap final) /\ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0)) /\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw /\
 exists nh th base count cv decoded nf lf ef,returned=[nh;th;base;count] /\
 FrontNameMeaning(heap final)nh(cv_name cv) /\
 Forall2(FrontNameMeaning(heap final))(paramWords(heap final)base count)(cv_lparams cv) /\
 denoteFullMemoryExpr levels(heap final)nf lf ef th=Some(cv_type cv) /\
 ExportC.cvOf(ExportC.stateLk rich)record=inr decoded /\decodeConstant cv=Some decoded /\
 U count=Z.of_nat(List.length(cvLevelParams record)).
Proof.
 intros Ready State Utf8 Size N T Pointer Run.
 destruct(checker_decl_cv_calls fuel s n ps ty returned final Run)as[AllowedN[AllowedT[nh[th[pv[NameCall[TypeCall[ParamsCall Returned]]]]]]]].
 assert(NameId:wordId n=cvName record)by exact(N AllowedN).
 assert(TypeId:wordId ty=cvType record)by exact(T AllowedT).
 destruct(checker_lp_put_pointer names levels lists graph persistent scratch fuel s ps(cvLevelParams record)pv final handles nameHandles levelHandles raw
 Ready State Size Pointer ParamsCall)as[Locals[Ready'[Prefix[State'[base[count[params[PV[Length[Params ParamsMeaning]]]]]]]]]].
 pose proof State as[[Shared Pool NameBounds LiteralBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct Exprs as[onf[olf[Physical OldDecoded]]].
 destruct(front_source_get AguaCheckerSourceProgram fuel "name_get" 64(W 70)(MemoSchema 72(W 64))"nsp_find" s n[nh]s nameHandles
 checker_name_get_lookup checker_nsp_find_lookup(proj1 Names)NameCall)as[_[found[HandleName[Found Fit]]]].
 injection Found as Same;subst found.
 destruct(front_source_get AguaCheckerSourceProgram fuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find" s ty[th]s handles
 checker_expr_get_lookup checker_esp_find_lookup Physical TypeCall)as[_[found[HandleType[Found FitT]]]].
 injection Found as Same;subst found.
 pose proof State' as[[Shared' Pool' NameBounds' LiteralBounds' ListBounds' Lists' Observed' Stores' Consts' Exprs' Levels' Names']Literals'].
 destruct Exprs' as[nf[lf[Physical' Decoded']]].
 destruct(decoded_ids_get Syntax.Name(FrontNameMeaning(heap final))nameHandles(st_names raw)(proj2 Names')_ _ HandleName)
 as[name[NameLookup NameMeaning]].
 destruct(decoded_ids_get Syntax.Expr(FullMemoryExprMeaning levels graph(heap final)nf lf)handles(st_exprs raw)Decoded' _ _ HandleType)
 as[value[TypeLookup TypeMeaning]].
 rewrite NameId in NameLookup;rewrite TypeId in TypeLookup.
 destruct(rich_constant_value raw rich record name params value Utf8 NameLookup TypeLookup Params)as[decoded[Rich Decode]].
 destruct(full_type_readback levels graph(heap final)nf lf th value Observed' TypeMeaning)as[ef Readback].
 split;[exact Locals|split;[exact Ready'|split;[exact Prefix|split;[exact State'|]]]].
 exists nh,th,base,count,(mkConstantVal name params value),decoded,nf,lf,ef.
 split;[rewrite Returned,PV;reflexivity|split;[exact NameMeaning|split;[exact ParamsMeaning|split;[exact Readback|split;[exact Rich|split;[exact Decode|exact Length]]]]]].
Qed.
Print Assumptions checker_decl_cv_source.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontDeclCvSource.v').write_text(TEXT)
    print('Generated original declaration constant-value physical decoding and rich ExportC correspondence.')
if __name__=='__main__':main()
