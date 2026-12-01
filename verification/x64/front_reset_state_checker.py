#!/usr/bin/env python3
"""Retain every semantic arena and declaration across original front_reset."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** The original reset retains all arena resources and every reconstructed
    ordinary or inductive declaration while clearing exactly the source-ID bindings. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontResetCode AguaLFrontResetState AguaLFrontResetArena
 AguaCheckerSourceProgram AguaCheckerFrontReset.
Import ListNotations X64Words AguaL AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontResetCode AguaLFrontResetState AguaLFrontResetArena.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_front_reset_retained names levels lists graph persistent scratch handles nameHandles levelHandles st
 fuel s values final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_reset"[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\heap final=frontResetMemory(heap s)/\
 TenSourceState names levels lists graph persistent scratch(heap final)[][][](clearedSourceState st)/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(st_decls st).
Proof.
 intros Before Ready Arena Run.
 destruct(checker_front_reset_execution fuel s values final Run)as[Values[Locals[Memory Accepted]]].
 split;[exact Values|split;[exact Locals|split;[exact Memory|]]].
 rewrite Memory;split.
 - exact(reset_ten_source names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st Before Accepted).
 - split;[apply reset_parameter_ready;exact Ready|].
   exact(reset_full_declaration_arena names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st(st_decls st)Before Accepted Ready Arena).
Qed.
Print Assumptions checker_front_reset_retained.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontResetState.v').write_text(TEXT)
    print('Generated complete original reset with retained semantic graphs and declaration rows.')


if __name__ == '__main__':
    main()
