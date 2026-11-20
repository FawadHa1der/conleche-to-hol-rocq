#!/usr/bin/env python3
"""Bind the composite constant-call memory footprint to actual source execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** The real constant call's composite footprint is derived from its
    source execution, including actual pool writes and both interners. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaMemoLayout AguaLFrontNodeConstAccepted
 AguaLFrontUniversePutState AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame
 AguaCheckerSourceProgram AguaCheckerFrontExpressionChildren AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead
 AguaCheckerFrontUniversePut AguaCheckerFrontUniverseListArena AguaCheckerFrontConstantArena.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaMemoLayout AguaLFrontNodeConstAccepted
 AguaLFrontUniversePutState AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_node_const_call_frame fuel s a b values final:PoolOK(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"node_const"[a;b]s=Ok(values,final)->
 ConstantCallFrame(heap s)(heap final).
Proof.
 intros Pool Run;destruct(node_const_accepted AguaCheckerSourceProgram fuel "node_const" "name_get" "ls_put" "intern_ls" "intern_const"
 64(W 70)(MemoSchema 72(W 64))"nsp_find"s a b values final checker_node_const_lookup checker_name_get_lookup checker_nsp_find_lookup Run)
 as(Allowed & nv & pv & sp & lv & sl & returned & Name & Put & Intern & Fit & Constant & Values).
 destruct(checker_ls_put_storage fuel s b pv sp Pool Put)as(_ & Write & _ & Prefix & _).
 exists(heap sl);split.
 - exists(heap sp);split;[exact Write|split;[exact Prefix|split]].
   + exact(universe_put_top_monotone fuel(heap s)b _ _ Pool(proj2(checker_ls_put_execution fuel s b pv sp Put))).
   + exact(checker_intern_ls_constructor_frame fuel sp _ _ lv sl Intern).
 - exact(checker_intern_const_constructor_frame fuel sl nv _ returned final Constant).
Qed.
Print Assumptions checker_node_const_call_frame.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontConstantCallFrame.v').write_text(TEXT)
 print('Generated the exact composite actual node_const footprint.')
if __name__=='__main__':main()
