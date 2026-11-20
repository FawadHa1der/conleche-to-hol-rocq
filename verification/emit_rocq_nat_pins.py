#!/usr/bin/env python3
"""Transcribe the committed pin share tables into typed, shared Rocq data.

The loader order and record-field order are read from the pinned Lean source.
Every index must refer backwards to the expected sort. Global sharing uses
structural tuple equality, not a collision-sensitive hash as an identity.
No certificate is assumed valid: these expressions remain checker input.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT.parent / 'upstream-con-leche'
CHUNK = 1200
SCHEMA = {
    'ns': ('Name', 'NStr', ('Name', 'String')),
    'nn': ('Name', 'NNum', ('Name', 'Nat')),
    'ls': ('Level', 'LSucc', ('Level',)),
    'lM': ('Level', 'LMax', ('Level', 'Level')),
    'lI': ('Level', 'LIMax', ('Level', 'Level')),
    'lp': ('Level', 'LParam', ('Name',)),
    'b': ('Expr', 'EBVar', ('Nat',)),
    'f': ('Expr', 'EFVar', ('Nat', 'Expr')),
    's': ('Expr', 'ESort', ('Level',)),
    'c': ('Expr', 'EConst', ('Name', 'Levels')),
    'a': ('Expr', 'EApp', ('Expr', 'Expr')),
    'lam': ('Expr', 'ELam', ('Expr', 'Expr')),
    'fa': ('Expr', 'EForall', ('Expr', 'Expr')),
    'le': ('Expr', 'ELet', ('Expr', 'Expr', 'Expr')),
    'ln': ('Expr', 'ELitNat', ('Nat',)),
    'lstr': ('Expr', 'ELitStr', ('String',)),
    'p': ('Expr', 'EProj', ('Name', 'Nat', 'Expr')),
}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def natural(value):
    if type(value) is not int or value < 0:
        raise ValueError(f'Not a natural: {value!r}')
    return value


def text(value):
    if not isinstance(value, str):
        raise ValueError('Expected string')
    # Syntax.Name and literal strings use UTF-8 bytes in this port.
    return tuple(value.encode('utf-8'))


def list_code(items):
    return '[' + ';'.join(items) + ']'


class Emitter:
    def __init__(self):
        self.nodes = []
        self.index = {}
        self.blobs = []

    def intern(self, tag, args):
        key = (tag, args)
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(key)
        return self.index[key]

    def blob(self, value, label):
        refs = []

        def ref(value, expected):
            if value == 'anon' and expected == 'Name':
                return -1
            if value == 'lzero' and expected == 'Level':
                return -2
            i = natural(value)
            if i >= len(refs):
                raise ValueError(f'{label}: non-backward reference {i}')
            result = refs[i]
            if SCHEMA[self.nodes[result][0]][0] != expected:
                raise ValueError(f'{label}: reference sort mismatch at {i}')
            return result

        for entry in value['entries']:
            if not isinstance(entry, list) or not entry or entry[0] not in SCHEMA:
                raise ValueError(f'{label}: malformed entry')
            tag = entry[0]
            fields = SCHEMA[tag][2]
            if len(fields) != len(entry) - 1:
                raise ValueError(f'{label}: entry arity mismatch')
            args = []
            for kind, item in zip(fields, entry[1:]):
                if kind == 'Nat':
                    args.append(natural(item))
                elif kind == 'String':
                    args.append(text(item))
                elif kind == 'Levels':
                    if not isinstance(item, list):
                        raise ValueError('Expected universe list')
                    args.append(tuple(ref(u, 'Level') for u in item))
                else:
                    args.append(ref(item, kind))
            refs.append(self.intern(tag, tuple(args)))
        root = ref(value['root'], 'Expr')
        self.blobs.append({'source': label, 'entry_count': len(refs), 'root_node': root,
                           'entry_mapping_sha256': sha(json.dumps(refs).encode())})
        return root

    def reference(self, i):
        if i == -1:
            return 'NAnon'
        if i == -2:
            return 'LZero'
        return f'SourceNatPinData{i // CHUNK:02d}.p{i:05d}'

    def declaration(self, i):
        tag, args = self.nodes[i]
        sort, ctor, fields = SCHEMA[tag]
        values = []
        for kind, arg in zip(fields, args):
            if kind == 'Nat':
                values.append(str(arg))
            elif kind == 'String':
                values.append(list_code(map(str, arg)))
            elif kind == 'Levels':
                values.append(list_code(self.reference(x) for x in arg))
            else:
                values.append(self.reference(arg))
        # Literals are separate constructors in the port's Syntax.Expr.
        if tag == 'ln':
            body = 'ELit (LitNat ' + values[0] + ')'
        elif tag == 'lstr':
            body = 'ELit (LitStr ' + values[0] + ')'
        else:
            body = ctor + ' ' + ' '.join(values)
        return f'Definition p{i:05d} : {sort} := {body}.\n'


def generate():
    loader = UPSTREAM / 'ConLeche/Kernel/NatOpPins.lean'
    codec = UPSTREAM / 'ConLeche/PinGen/Dump.lean'
    pin_files = re.findall(r'include_str "(../../pins/[^"\n]+\.json)"', loader.read_text())
    order_block = codec.read_text().split('def pinSetOpOrder : List String :=', 1)[1].split('\n\n', 1)[0]
    order = re.findall(r'"(Nat\.[A-Za-z]+)"', order_block)
    if len(pin_files) != 3 or order != ['Nat.div', 'Nat.mod', 'Nat.gcd', 'Nat.land', 'Nat.lor', 'Nat.xor', 'Nat.shiftLeft', 'Nat.shiftRight']:
        raise ValueError('Review changed upstream loader order or record fields')
    files = [loader, codec, UPSTREAM / 'ConLeche/Kernel/NatOpPinSet.lean']
    emitter = Emitter()
    variants = []
    for variant, name in enumerate(pin_files):
        path = (loader.parent / name).resolve()
        if path.parent != (UPSTREAM / 'pins').resolve():
            raise ValueError('Pin path escaped committed pins directory')
        files.append(path)
        dump = json.loads(path.read_text())
        if dump['format'] != 'con-leche-natop-pins/4':
            raise ValueError('Unexpected pin format')
        names = [op['op'] for op in dump['ops']]
        if len(names) != len(set(names)) or set(names) != set(order):
            raise ValueError('Unexpected duplicate or missing operation')
        pins, proofs, type_pins = [], [], []
        for op_name in order:
            op = next(o for o in dump['ops'] if o['op'] == op_name)
            prefix = path.name + ':' + op_name
            pins.append(emitter.blob(op['pin'], prefix + ':pin'))
            proofs.append([emitter.blob(b, prefix + f':proof:{j}') for j, b in enumerate(op['proofs'])])
            pairs = []
            for j, pair in enumerate(op['typePins']):
                parts = pair['name'].split('.')
                if not all(parts) or not all(p.isascii() and p.isidentifier() for p in parts):
                    raise ValueError('Review non-simple Lean String.toName conversion')
                n = 'NAnon'
                for part in parts:
                    n = '(NStr ' + n + ' ' + list_code(map(str, text(part))) + ')'
                pairs.append((n, emitter.blob(pair['type'], prefix + f':type:{j}')))
            type_pins.append(pairs)
        variants.append((dump['toolchain'], pins, proofs, type_pins))
    generated = {}
    count = (len(emitter.nodes) + CHUNK - 1) // CHUNK
    for chunk in range(count):
        name = f'SourceNatPinData{chunk:02d}'
        imports = 'Syntax' + ''.join(f' SourceNatPinData{i:02d}' for i in range(chunk))
        body = ('(** Generated typed pin data; see verification/pins/source-nat-pins.json. *)\n'
                'From Stdlib Require Import Lists.List.\nFrom ConLeche Require Import ' + imports + '.\n'
                'Import ListNotations.\n')
        # Within a compilation unit the file module prefix is not yet bound.
        body += ''.join(emitter.declaration(i).replace(name + '.', '')
                        for i in range(chunk * CHUNK, min((chunk + 1) * CHUNK, len(emitter.nodes))))
        generated['rocq/' + name + '.v'] = body
    imports = ' '.join(f'SourceNatPinData{i:02d}' for i in range(count))
    body = ('(** Generated committed variants in the actual loader order. Certificate\n'
            '    terms are data, rechecked by the existing checker, not new axioms. *)\n'
            'From Stdlib Require Import Lists.List.\nFrom ConLeche Require Import Syntax NatWfChecks ' + imports + '.\n'
            'Import ListNotations.\nModule SourceNatPins.\n')
    for variant, (tc, pins, proofs, type_pins) in enumerate(variants):
        values = [list_code(map(str, text(tc)))] + [emitter.reference(i) for i in pins]
        values += [list_code(emitter.reference(i) for i in ps) for ps in proofs]
        values += [list_code('(' + n + ',' + emitter.reference(i) + ')' for n, i in pairs) for pairs in type_pins]
        body += f'Definition variant{variant} : NatWfChecks.PinSet := NatWfChecks.mkPinSet\n ' + '\n '.join(values) + '.\n'
    body += 'Definition pinSets := [variant0;variant1;variant2].\nEnd SourceNatPins.\n'
    generated['rocq/SourceNatPins.v'] = body
    manifest = {'upstream_sources': {str(p.relative_to(UPSTREAM)): sha(p.read_bytes()) for p in files},
                'variant_order': [tc for tc, *_ in variants], 'field_order': order,
                'blob_count': len(emitter.blobs), 'source_entry_count': sum(b['entry_count'] for b in emitter.blobs),
                'shared_node_count': len(emitter.nodes), 'blobs': emitter.blobs,
                'generated_sha256': {p: sha(s.encode()) for p, s in generated.items()},
                'note': 'Typed data transcription. All certificates still pass through the checker; no acceptance or model is supplied.'}
    generated['verification/pins/source-nat-pins.json'] = json.dumps(manifest, indent=2) + '\n'
    return generated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    generated = generate()
    for name, content in generated.items():
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit('Pin transcription mismatch: ' + name)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(('Checked' if args.check else 'Generated'), len(generated) - 1, 'Rocq pin data modules')


if __name__ == '__main__':
    main()
