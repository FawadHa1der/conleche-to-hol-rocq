#!/usr/bin/env python3
"""Connect the three actual frontend memo-clear functions to epoch reset."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    specs = [('nid_sp_clear', 72, 64), ('lid_sp_clear', 73, 66), ('eid_sp_clear', 74, 68)]
    ids = {n: next(i for i, f in enumerate(functions) if f[0] == n) for n, _, _ in specs}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({i // 32 for i in ids.values()}))
    text = fr'''(** Exact original frontend sparse-ID clears, including guarded stamp
    increment, physical old-slot retention and empty logical relations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaMemoRelation AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke
 AguaLFrontIdSparseRelation AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaMemoRelation AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke AguaLFrontIdSparseRelation.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, array, control in specs:
        text += fr'''Theorem checker_{name}_definition:
 AguaCheckerSourceFn{ids[name]:04d}=exactMemoClear(MemoSchema {array}(W {control})).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=
 Some(exactMemoClear(MemoSchema {array}(W {control}))).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
    text += 'Local Opaque AguaCheckerSourceProgram.\n'
    for name, array, control in specs:
        text += fr'''Theorem checker_{name}_empty fuel s values final table:
 FrontSparseRelation(MemoSchema {array}(W {control}))(heap s)table->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{name}"[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 heap final=memoClearMemory(MemoSchema {array}(W {control}))(heap s)/\
 FrontSparseRelation(MemoSchema {array}(W {control}))(heap final)(fun _=>None).
Proof. intros Relation Run;eapply memo_clear_invoke_empty;
 [discriminate|exact checker_{name}_lookup|exact Relation|exact Run]. Qed.
Print Assumptions checker_{name}_empty.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontMemoClear.v').write_text(text)
    print('Generated three original frontend clear functions and empty-table contracts.')


if __name__ == '__main__':
    main()
