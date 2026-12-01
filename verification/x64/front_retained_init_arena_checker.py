#!/usr/bin/env python3
"""Connect original front_init to retained semantic frontend state."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = '(** Full original retained front_init, preserving the prelude declaration\n    arena while restoring its anonymous-name and zero-level source bindings. *)\nFrom Stdlib Require Import Lists.List Strings.String ZArith.ZArith.\nFrom ConLeche Require Import Frontend X64Words AguaL AguaLFrontTenSourceState AguaLFrontEightSourceState\n AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed\n AguaLFrontResetState AguaLFrontPreludePrefix AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension\n AguaCheckerSourceProgram AguaCheckerFrontRetainedInit AguaCheckerFrontInitializedParams\n AguaCheckerFrontDeclarationArrayFrame AguaCheckerByteFrame.\nImport ListNotations X64Words AguaL AguaLFrontTenSourceState AguaLFrontEightSourceState\n AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed AguaLFrontResetState AguaLFrontPreludePrefix AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.\nOpen Scope string_scope.\nUnset Implicit Arguments.\nLocal Opaque AguaCheckerSourceProgram exec invoke.\nTheorem checker_front_retained_init_arena names levels lists graph persistent scratch st fuel s values final:\n TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState st)->\n ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->\n invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]s=Ok(values,final)->\n values=[W 0]/\\locals final=locals s/\\(forall array,AguaL.bytes(heap final)array=AguaL.bytes(heap s)array)/\\ParamReady(heap final)/\\\n exists names\' levels\' nv lv,\n TenSourceState names\' levels\' lists graph persistent scratch(heap final)[][(0%nat,nv)][(0%nat,lv)](resetSourceDeclarations(st_decls st))/\\\n FullDeclarationArena levels\'(heap final)(st_decls st).\nProof.\n intros Before Ready Arena Run.\n destruct(checker_front_retained_init names levels lists graph persistent scratch st fuel s values final Before Run)\n as[Values[Locals[names\'[levels\'[nv[lv[Names[Levels After]]]]]]]].\n destruct(checker_front_init_params names levels fuel s values final Ready(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before))Run)\n as[_[_ ReadyAfter]].\n destruct(checker_declaration_arrays_frame "front_init" fuel[]s values final checker_declaration_front_init_frame_member Run)as[Rows Params].\n split;[exact Values|split;[exact Locals|split]].\n - intro array;exact(@checker_source_byte_frame fuel "front_init"[]s values final Run array).\n - split;[exact ReadyAfter|exists names\',levels\',nv,lv;split;[exact After|]].\n   eapply(full_declaration_mixed_arena names names\' levels levels\' lists lists graph graph persistent persistent scratch scratch\n    (heap s)(heap final)[][][][(0%nat,nv)][][(0%nat,lv)](clearedSourceState st)(resetSourceDeclarations(st_decls st))(st_decls st));\n   try exact Before;try exact After;try exact Names;try exact Levels;try exact Rows;try exact Params;try exact Ready;try exact Arena;\n   cbv[UniverseListViewsExtend ExprViewsExtend];intros;assumption.\nQed.\nPrint Assumptions checker_front_retained_init_arena.\n'

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontRetainedInitArena.v').write_text(TEXT)
    print('Generated original retained frontend initialization contract.')

if __name__ == '__main__':
    main()
