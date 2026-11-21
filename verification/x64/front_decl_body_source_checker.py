#!/usr/bin/env python3
"""Derive actual expression body lookup and full physical/UTF-8 readback."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax ExportC X64Words AguaL AguaLArenaMemoLayout
 AguaLArenaFullExprMemory AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontIdAccepted
 AguaLFrontSourcePayloadNatural AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback AguaLFrontUtf8Syntax AguaLFrontUtf8State
 AguaCheckerSourceProgram AguaCheckerFrontExpression AguaCheckerFrontSparseRead.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaFullExprMemory
 AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontIdAccepted AguaLFrontSourcePayloadNatural
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback
 AguaLFrontUtf8Syntax AguaLFrontUtf8State.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_decl_body_source names levels lists graph persistent scratch fuel s index source returned final
 handles nameHandles levelHandles raw rich:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->NaturalValue index source->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_get"[index]s=Ok(returned,final)->
 final=s/\exists handle value decoded nf lf ef,returned=[handle]/\
 table_get(st_exprs raw)source=Some value/\ExportC.expr(ExportC.stateLk rich)source=inr decoded/\
 decodeExpr value=Some decoded/\denoteFullMemoryExpr levels(heap s)nf lf ef handle=Some value.
Proof.
 intros State Utf8 Natural Run.
 destruct(front_id_get_accepted AguaCheckerSourceProgram fuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find"
 s index returned final checker_expr_get_lookup checker_esp_find_lookup Run)as[Same[Allowed[handle Returned]]].
 subst final returned;split;[reflexivity|].
 pose proof State as[[Shared Pool NameBounds LiteralBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct Exprs as[nf[lf[Physical Decoded]]].
 destruct(front_source_get AguaCheckerSourceProgram fuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find"
 s index[handle]s handles checker_expr_get_lookup checker_esp_find_lookup Physical Run)
 as[_[found[Handle[Found Fit]]]].
 injection Found as Same;subst found.
 destruct(decoded_ids_get Syntax.Expr(FullMemoryExprMeaning levels graph(heap s)nf lf)handles(st_exprs raw)Decoded _ _ Handle)
 as[value[Lookup Meaning]].
 change(table_get(st_exprs raw)(Z.to_nat(U index))=Some value)in Lookup;rewrite(Natural Allowed)in Lookup.
 destruct(utf8_table_get _ _(utf8_exprs _ _ Utf8)source value Lookup)as[decoded[Rich Decode]].
 destruct(full_type_readback levels graph(heap s)nf lf handle value Observed Meaning)as[ef Readback].
 exists handle,value,decoded,nf,lf,ef;split;[reflexivity|split;[exact Lookup|split]].
 - cbv beta iota zeta delta[ExportC.expr ExportC.stateLk ExportC.lookup];rewrite Rich;reflexivity.
 - split;assumption.
Qed.
Print Assumptions checker_decl_body_source.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontDeclBodySource.v').write_text(TEXT)
    print('Generated actual declaration body physical and rich UTF-8 correspondence.')
if __name__=='__main__':main()
