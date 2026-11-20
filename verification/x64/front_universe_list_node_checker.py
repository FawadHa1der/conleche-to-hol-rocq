#!/usr/bin/env python3
"""Bind original ls_node to exact physical universe-list offset/length readback."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPoolReadback AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListNodeCode AguaLArenaUniverseListNodeRead AguaLArenaUniverseListNodeView
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerSourcePart@PART@.
Import ListNotations X64Words AguaL AguaLArenaPoolReadback AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListNodeCode AguaLArenaUniverseListNodeRead AguaLArenaUniverseListNodeView.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_ls_node_definition:AguaCheckerSourceFn@INDEX@=exactUniverseListNode AguaCheckerSourceData0000.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_ls_node_lookup:lookup AguaCheckerSourceProgram "ls_node"=Some(exactUniverseListNode AguaCheckerSourceData0000).
Proof. rewrite <-checker_ls_node_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_ls_node_words fuel s h key values final:physicalUniverseListView(heap s)h=Some key->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_node"[h]s=Ok(values,final)->
 final=s /\exists o l,values=[o;l] /\poolWords(heap s)o l=key.
Proof. intro View;apply universe_list_node_words with(table:=AguaCheckerSourceData0000);[exact View|exact checker_ls_node_lookup]. Qed.
Print Assumptions checker_ls_node_definition.
Print Assumptions checker_ls_node_words.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='ls_node')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontUniverseListNode.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated exact original ls_node offset/length and physical sequence correspondence.')
if __name__=='__main__':main()
