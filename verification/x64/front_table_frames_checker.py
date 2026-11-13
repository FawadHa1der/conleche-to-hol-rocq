#!/usr/bin/env python3
"""Check that each actual frontend ID family preserves the other table."""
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
    ids = {f[0]: i for i, f in enumerate(functions)}
    names = ['name_get','name_fresh','name_put','level_get','level_fresh','level_put','nsp_find','nsp_put','lsp_find','lsp_put']
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({ids[n]//32 for n in names}))
    text = r'''(** Exact source footprints of both ID families prove preservation of
    the other complete dense/sparse table, including nonempty maps. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLFrontTableFrame AguaLFrontTableEffects
  AguaCheckerFrontIdEffects AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontTableFrame AguaLFrontTableEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
    text = text.replace('AguaCheckerFrontIdEffects AguaCheckerSourceProgram.', 'AguaCheckerFrontIdEffects AguaCheckerSourceProgram ' + parts + '.')
    for stem, memo, array, counter, otherMemo, stamp in [('name','nsp',65,71,73,66),('level','lsp',64,70,72,64)]:
        names = [stem+'_get', stem+'_fresh', stem+'_put', memo+'_find', memo+'_put']
        listed = ';'.join('"'+n+'"' for n in names)
        text += f'Definition checker_{stem}_id_names := [{listed}].\n'
        text += f'Definition checker_{stem}_id_calls name := existsb (String.eqb name) checker_{stem}_id_names.\n'
        for n in names:
            text += fr'''Theorem checker_{n}_other_table_footprint :
  frontTableSafeb {array} (W {counter}) (MemoSchema {otherMemo} (W {stamp})) checker_{stem}_id_calls
    (body AguaCheckerSourceFn{ids[n]:04d})=true.
Proof. vm_compute;reflexivity. Qed.
'''
        text += fr'''Theorem checker_{stem}_id_closed :
  FrontTableClosed {array} (W {counter}) (MemoSchema {otherMemo} (W {stamp})) checker_{stem}_id_calls AguaCheckerSourceProgram.
Proof.
  intros name fd Allowed Lookup;unfold checker_{stem}_id_calls in Allowed;
    apply existsb_exists in Allowed as [selected [Inside Equal]];apply String.eqb_eq in Equal;subst name.
  unfold checker_{stem}_id_names in Inside;cbn [In] in Inside.
'''
        pattern = 'Impossible'
        for _ in names:
            pattern = '[Equal|'+pattern+']'
        text += '  destruct Inside as '+pattern+'.\n'
        for n in names:
            text += f'  - subst selected;rewrite checker_{n}_frame_lookup in Lookup;injection Lookup as Same;subst fd;exact checker_{n}_other_table_footprint.\n'
        text += '  - contradiction.\nQed.\n'
        text += fr'''Theorem checker_{stem}_id_other_table_frame name fuel args state values final :
  In name checker_{stem}_id_names ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) name args state=Ok(values,final) ->
  locals final=locals state /\
  FrontTableFrame {array} (W {counter}) (MemoSchema {otherMemo} (W {stamp})) (heap state) (heap final).
Proof.
  intros Member Run;eapply (front_table_invoke_frame {array} (W {counter}) (MemoSchema {otherMemo} (W {stamp})) checker_{stem}_id_calls);
    [exact checker_{stem}_id_closed| |exact Run].
  unfold checker_{stem}_id_calls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl].
Qed.
Print Assumptions checker_{stem}_id_closed.
Print Assumptions checker_{stem}_id_other_table_frame.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontTableFrames.v').write_text(text)
    print('Generated exact cross-table footprint certificates for ten functions.')


if __name__ == '__main__':
    main()
