#!/usr/bin/env python3
"""Derive source name/expression meaning from actual original getters."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax Frontend X64Words AguaL AguaLArenaMemoLayout
 AguaLFrontIdAccepted AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontSourcePayloadNatural
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameMeaning AguaLFrontFullMemoryExprTable
 AguaLFrontFullTypeReadback AguaLFrontDeclRowMeaning
 AguaCheckerSourceProgram AguaCheckerFrontIdDecoding AguaCheckerFrontExpression AguaCheckerFrontSparseRead.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout
 AguaLFrontIdAccepted AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontSourcePayloadNatural
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameMeaning AguaLFrontFullMemoryExprTable
 AguaLFrontFullTypeReadback AguaLFrontDeclRowMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_name_get_meaning names levels lists graph persistent scratch fuel s id index returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->NaturalValue id index->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_get"[id]s=Ok(returned,final)->
 final=s/\exists handle name,returned=[handle]/\table_get(st_names raw)index=Some name/\FrontNameMeaning(heap s)handle name/\U handle<4294967296.
Proof.
 intros State Natural Run.
 destruct(front_id_get_accepted _ fuel "name_get" 64(W 70)(MemoSchema 72(W 64))"nsp_find" s id returned final checker_name_get_lookup checker_nsp_find_lookup Run)
 as[Final[Allowed[handle Returned]]];subst final returned.
 pose proof State as[[Shared Pool NameBounds LiteralBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct(front_source_get _ fuel "name_get" 64(W 70)(MemoSchema 72(W 64))"nsp_find" s id[handle]s nameHandles
 checker_name_get_lookup checker_nsp_find_lookup(proj1 Names)Run)as[_[found[Handle[Returned Fit]]]].
 injection Returned as <-.
 destruct(decoded_ids_get Syntax.Name(FrontNameMeaning(heap s))nameHandles(st_names raw)(proj2 Names)_ _ Handle)as[name[Lookup Meaning]].
 assert(Index:wordId id=index)by exact(Natural Allowed);rewrite Index in Lookup.
 split;[reflexivity|exists handle,name;split;[reflexivity|split;[exact Lookup|split;assumption]]].
Qed.
Theorem checker_inductive_expr_get_meaning names levels lists graph persistent scratch fuel s id index returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->NaturalValue id index->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_get"[id]s=Ok(returned,final)->
 final=s/\exists handle value,returned=[handle]/\table_get(st_exprs raw)index=Some value/\FullExpressionReadback levels(heap s)handle value/\U handle<4294967296.
Proof.
 intros State Natural Run.
 destruct(front_id_get_accepted _ fuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find" s id returned final checker_expr_get_lookup checker_esp_find_lookup Run)
 as[Final[Allowed[handle Returned]]];subst final returned.
 pose proof State as[[Shared Pool NameBounds LiteralBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct Exprs as[nf[lf[Physical Decoded]]].
 destruct(front_source_get _ fuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find" s id[handle]s handles
 checker_expr_get_lookup checker_esp_find_lookup Physical Run)as[_[found[Handle[Returned Fit]]]].
 injection Returned as <-.
 destruct(decoded_ids_get Syntax.Expr(FullMemoryExprMeaning levels graph(heap s)nf lf)handles(st_exprs raw)Decoded _ _ Handle)as[value[Lookup Meaning]].
 assert(Index:wordId id=index)by exact(Natural Allowed);rewrite Index in Lookup.
 destruct(full_type_readback levels graph(heap s)nf lf handle value Observed Meaning)as[ef Readback].
 split;[reflexivity|exists handle,value;split;[reflexivity|split;[exact Lookup|split;[exists nf,lf,ef;exact Readback|exact Fit]]]].
Qed.
Print Assumptions checker_inductive_name_get_meaning.
Print Assumptions checker_inductive_expr_get_meaning.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveGetterMeaning.v').write_text(TEXT)
 print('Generated actual original name/expression getter rich-source meaning and exact unchanged states.')
if __name__=='__main__':main()
