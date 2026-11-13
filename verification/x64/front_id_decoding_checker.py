#!/usr/bin/env python3
"""Check actual dense identifier getters and putters against packed-lane contracts."""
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
    names = ['name_get', 'name_put', 'level_get', 'level_put']
    ids = {n: next(i for i, f in enumerate(functions) if f[0] == n) for n in names}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({i // 32 for i in ids.values()}))
    text = fr'''(** Dense branches of all four actual name/level ID operations.
    Sparse fallback remains part of the exact bodies and is proved separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLHeapWrites AguaLArenaMemory
  AguaLFrontDense AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdBinding AguaLFrontIdOverwrite
  AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words X64CompilerBin AguaL AguaLHeapWrites AguaLArenaMemory
  AguaLFrontDense AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdBinding AguaLFrontIdOverwrite.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for stem, array, counter, sparse, finder, putter in [
            ('name', 64, 70, 72, 'nsp_find', 'nsp_put'),
            ('level', 65, 71, 73, 'lsp_find', 'lsp_put')]:
        for op, definition in [
                ('get', f'exactFrontIdGet {array} (W {counter}) {sparse} "{finder}"'),
                ('put', f'exactFrontIdPut {array} (W {counter}) "{finder}" "{putter}"')]:
            name = stem + '_' + op
            text += fr'''Theorem checker_{name}_definition : AguaCheckerSourceFn{ids[name]:04d} = {definition}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_lookup : lookup AguaCheckerSourceProgram "{name}" = Some ({definition}).
Proof. rewrite <- checker_{name}_definition; vm_compute; reflexivity. Qed.
'''
    text += 'Local Opaque AguaCheckerSourceProgram.\n'
    for stem, array, counter, sparse, finder, putter in [
            ('name', 64, 70, 72, 'nsp_find', 'nsp_put'),
            ('level', 65, 71, 73, 'lsp_find', 'lsp_put')]:
        text += fr'''Theorem checker_{stem}_get_dense fuel state i values final :
  U i < U (readWord (heap state) (tier0 1) (W {counter})) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_get" [i] state = Ok (values,final) ->
  values = [frontDenseRead (heap state) {array} i] /\ final = state.
Proof.
  intros Inside Run; eapply front_id_get_dense_invoke;
    [exact checker_{stem}_get_lookup | exact Inside | exact Run].
Qed.
Theorem checker_{stem}_put_append fuel state i value values final :
  i = readWord (heap state) (tier0 1) (W {counter}) ->
  U (evalBin BShr i (W 1)) < U (len64 (heap state) (tier0 {array})) ->
  U value < 4294967296 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;value] state = Ok (values,final) ->
  values = [W 0] /\ locals final = locals state /\
  heap final = frontIdAppend (heap state) {array} (W {counter}) i value /\
  frontDenseRead (heap final) {array} i = value /\
  (forall other, other <> i -> frontDenseRead (heap final) {array} other = frontDenseRead (heap state) {array} other) /\
  readWord (heap final) (tier0 1) (W {counter}) = add i (W 1).
Proof.
  intros Frontier Room Fits Run.
  destruct (front_id_put_append_invoke AguaCheckerSourceProgram fuel "{stem}_put" {array} (W {counter}) "{finder}" "{putter}"
    state i value values final checker_{stem}_put_lookup Frontier Room Run) as [Values [Locals [Memory [Half Ctl]]]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Memory|]; rewrite Memory.
  split; [apply front_id_append_read; [discriminate|exact Fits|exact Half]|].
  split; [intros other Different;apply front_id_append_other; [discriminate|congruence]|].
  apply front_id_append_prefix; exact Ctl.
Qed.
Theorem checker_{stem}_put_overwrite fuel state i value values final :
  U i < U (readWord (heap state) (tier0 1) (W {counter})) ->
  U value < 4294967296 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "{stem}_put" [i;value] state = Ok (values,final) ->
  values = [W 0] /\ locals final = locals state /\
  heap final = set32 (heap state) (tier0 {array}) i value /\
  frontDenseRead (heap final) {array} i = value /\
  (forall other, other <> i -> frontDenseRead (heap final) {array} other = frontDenseRead (heap state) {array} other).
Proof.
  intros Inside Fits Run.
  destruct (front_id_put_overwrite_invoke AguaCheckerSourceProgram fuel "{stem}_put" {array} (W {counter}) "{finder}" "{putter}"
    state i value values final checker_{stem}_put_lookup Inside Run) as [Values [Locals [Memory Half]]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Memory|]; rewrite Memory.
  split; [apply front_dense_write_handle; [exact Fits|unfold bound;rewrite half_index_unsigned;exact Half]|].
  intros other Different; apply front_dense_write_other; congruence.
Qed.
Print Assumptions checker_{stem}_get_dense.
Print Assumptions checker_{stem}_put_append.
Print Assumptions checker_{stem}_put_overwrite.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontIdDecoding.v').write_text(text)
    print('Generated actual name/level dense ID decoding and update contracts.')


if __name__ == '__main__':
    main()
