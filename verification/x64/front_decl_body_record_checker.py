#!/usr/bin/env python3
"""Discharge original body dispatch from the classified complete source record."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural
 AguaLFrontApplyDeclCode AguaLFrontDeclAcceptedMetadata AguaLFrontDeclRichAssembly AguaLFrontDeclSourceParts
 AguaLFrontDeclRowMeaning AguaCheckerSourceProgram AguaCheckerFrontDeclBodySource.
Import ListNotations ScanTypes X64Words AguaL AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural
 AguaLFrontApplyDeclCode AguaLFrontDeclAcceptedMetadata AguaLFrontDeclRichAssembly AguaLFrontDeclSourceParts AguaLFrontDeclRowMeaning.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_decl_body_record names levels lists graph persistent scratch fuel s index handle hint height record values
 handles nameHandles levelHandles raw rich:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->ClassifiedMetadata hint height record values->
 (forall source,declarationBody record=Some source->NaturalValue index source)->
 (if declHasValue(hd(W 0)values)then index<>W 18446744073709551615/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_get"[index]s=Ok([handle],s)
 else handle=W 0)->
 exists value decoded,DeclarationBodyResult(ExportC.stateLk rich)record value decoded/\
 (declHasValue(hd(W 0)values)=true->FullExpressionReadback levels(heap s)handle value).
Proof.
 intros State Utf8 Classified Natural Call.
 destruct Classified as[c|c v h Hint|c v|c v|c text code q Code Text];
 cbn[hd]in Call|-*;change(declHasValue(W 1))with false in *;
 change(declHasValue(W 2))with true in *;change(declHasValue(W 3))with true in *;
 change(declHasValue(W 4))with true in *;change(declHasValue(W 5))with false in *.
 - exists(ESort LZero),(ESort LZero);split;[exact I|discriminate].
 - destruct Call as[Allowed Run].
   destruct(checker_decl_body_source names levels lists graph persistent scratch fuel s index v[handle]s
   handles nameHandles levelHandles raw rich State Utf8(Natural v eq_refl)Run)
   as(_ & found & value & decoded & nf & lf & ef & Returned & Lookup & Read & Decode & Physical).
   injection Returned as Same;subst found;exists value,decoded;split;[split;assumption|intros _;exists nf,lf,ef;exact Physical].
 - destruct Call as[Allowed Run].
   destruct(checker_decl_body_source names levels lists graph persistent scratch fuel s index v[handle]s
   handles nameHandles levelHandles raw rich State Utf8(Natural v eq_refl)Run)
   as(_ & found & value & decoded & nf & lf & ef & Returned & Lookup & Read & Decode & Physical).
   injection Returned as Same;subst found;exists value,decoded;split;[split;assumption|intros _;exists nf,lf,ef;exact Physical].
 - destruct Call as[Allowed Run].
   destruct(checker_decl_body_source names levels lists graph persistent scratch fuel s index v[handle]s
   handles nameHandles levelHandles raw rich State Utf8(Natural v eq_refl)Run)
   as(_ & found & value & decoded & nf & lf & ef & Returned & Lookup & Read & Decode & Physical).
   injection Returned as Same;subst found;exists value,decoded;split;[split;assumption|intros _;exists nf,lf,ef;exact Physical].
 - exists(ESort LZero),(ESort LZero);split;[exact I|discriminate].
Qed.
Print Assumptions checker_decl_body_record.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontDeclBodyRecord.v').write_text(TEXT)
    print('Generated complete ordinary source body-dispatch correspondence.')
if __name__=='__main__':main()
