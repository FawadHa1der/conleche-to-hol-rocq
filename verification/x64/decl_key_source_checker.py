#!/usr/bin/env python3
"""Connect actual original preparation lookup to the audited source name/key semantics."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 text='From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.\nFrom ConLeche Require Import Syntax SourcePrepareFront X64Words AguaL AguaLArenaNameGraphExtension\n AguaLFrontNameMeaning AguaLFrontTenSourceState AguaLFrontFullDeclarationRow AguaLDeclKey AguaLDeclSourceKey\n AguaCheckerDeclKey AguaCheckerSourceProgram.\nImport ListNotations X64Words AguaL AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLFrontTenSourceState\n AguaLFrontFullDeclarationRow AguaLDeclKey AguaLDeclSourceKey.\nOpen Scope string_scope.\nOpen Scope Z_scope.\nUnset Implicit Arguments.\nLocal Opaque AguaCheckerSourceProgram exec invoke declKeyRead.\nTheorem checker_decl_key_source names levels lists graph persistent scratch fuel s index declaration values final handles nameHandles levelHandles raw:\n TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->\n FullDeclarationRow levels(heap s)index declaration->\n invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_key"[index]s=Ok(values,final)->\n exists key names\',values=[key]/\\NameViewsExtend names names\'/\\\n TenSourceState names\' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\\\n FrontNameMeaning(heap final)key(SourcePrepareFront.key declaration).\nProof.\n intros Before Row Run.\n destruct(checker_decl_key names levels lists graph persistent scratch fuel s index values final handles nameHandles levelHandles raw Before Run)\n as(key & names\' & Values & Views & After & Result).\n exists key,names\';split;[exact Values|split;[exact Views|split;[exact After|]]].\n pose proof(full_row_key levels(heap s)index declaration Row)as Meaning.\n destruct(declKeyRead(heap s)index)as[direct|].\n - destruct Result as[Same Final];subst key final;exact Meaning.\n - rewrite Meaning;exact Result.\nQed.\nPrint Assumptions checker_decl_key_source.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerDeclKeySource.v').write_text(text)
 print('Generated actual source preparation membership/key correspondence.')
if __name__=='__main__':main()
