"""Extract the finite-set prerequisite for source_cached_instantiation_cache.

The pinned Hol_fast image ends at lists.ml. This separate module uses the
original FINITE, FINREC, ITSET and CARD from the same release. The slice
includes SET_TAC's dependencies but does not load int.ml or execute HOL.
Print the proposed audit manifest by default, or ML bytes with --source.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import tarfile

RECOVERY = Path(__file__).resolve().with_name('hol-core-source-recovery-v1.json')
RECOVERY_SHA = '7c04ee265873551da22e91b695e21361bc0a9e2c256a391f5fed80d71237c741'
MEMBER = 'hol-light-3.1.0+git20260619/sets.ml'
MEMBER_SHA = '1e1ed89a8b2fe689105f3ff49866588b85a32568b35ad6be2d4ee211796d2ecb'
UNIT = 'Hol_knot_sets'
UNIT_SHA = '36625cf2a8d7dcc0cf1154c16298dbd6afc272923008f47e366e4314b684ebb3'
# One-based, inclusive. Retain the copyright notice and only the required
# parser directives, definitions, tactic and lemmas through CARD_CLAUSES.
RANGES = ((1, 10), (18, 25), (38, 220), (276, 306), (320, 333),
          (403, 405), (683, 685), (1259, 1270), (1386, 1407), (1433, 1439),
          (1800, 1953), (1992, 2001))
HEADS = ('IN GSPEC SETSPEC EMPTY INSERT UNIV UNION UNIONS INTER INTERS DIFF '
         'DELETE SUBSET PSUBSET DISJOINT SING FINITE INFINITE IMAGE INJ SURJ '
         'BIJ CHOICE REST FINREC ITSET CARD').split()
EXPORTS = ('EXTENSION IN_ELIM_THM NOT_IN_EMPTY IN_INSERT FINITE_EMPTY '
           'FINITE_INSERT CARD_CLAUSES').split()
QUOTED = re.compile(r'^let\s+([A-Z_,0-9]+)\s*=\s*'
                    r'(new_definition|new_inductive_definition|'
                    r'new_recursive_definition num_RECURSION|prove\s*\()\s*'
                    r'\x60([^\x60]+)\x60', re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bindings(source):
    """Separate the inductive registration from ordinary defining equations."""
    declarations, inductives, exports, heads = [], [], [], []
    for names, form, quote in QUOTED.findall(source.decode('ascii')):
        name, *others = names.split(',')
        item = dict(unit=UNIT, name=UNIT + '.' + name, local_name=name,
                    quotation=quote, quotation_sha256=digest(quote.encode()))
        kind = form.split()[0]
        if kind == 'prove':
            if name in EXPORTS:
                exports.append(item)
            continue
        head = {'INSERT_DEF': 'INSERT', 'FINITE_RULES': 'FINITE'}.get(name, name)
        heads.append(head)
        if kind == 'new_inductive_definition':
            inductives.append(dict(item, kind=kind, head=head,
                                   witnesses=[UNIT + '.' + n for n in [name, *others]]))
        else:
            declarations.append(dict(item, kind=kind, head=head))
    if (heads != HEADS or [r['local_name'] for r in exports] != EXPORTS
            or len(inductives) != 1 or len(declarations) != 26):
        raise ValueError('unexpected finite-set registrations')
    return dict(expected_new_constants=heads, expected_exact_exports=exports,
                expected_exact_declaration_bindings=declarations,
                expected_inductive_bindings=inductives)


def prepare(inputs=None, archive=None):
    """Return (manifest, ML bytes), and optionally pin inputs in the runner."""
    pins = {}

    def read(path, expected):
        data = path.read_bytes()
        if digest(data) != expected:
            raise ValueError('changed source input ' + str(path))
        pins[str(path)] = expected
        return data

    recovery = json.loads(read(RECOVERY, RECOVERY_SHA))
    path = Path(archive or recovery['archive']).resolve(strict=True)
    data = read(path, recovery['archive_sha256'])
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:xz') as tar:
        entry = tar.getmember(MEMBER)
        if not entry.isfile():
            raise ValueError('expected regular sets.ml')
        original = tar.extractfile(entry).read()
    if digest(original) != MEMBER_SHA:
        raise ValueError('changed sets.ml')
    lines = original.splitlines(keepends=True)
    source = b'open Hol_fast;;\n\n' + b'\n'.join(
        b''.join(lines[a - 1:b]) for a, b in RANGES)
    if digest(source) != UNIT_SHA:
        raise ValueError('changed finite-set slice')
    extractor = Path(__file__).resolve()
    pins[str(extractor)] = digest(extractor.read_bytes())
    plan = dict(unit=UNIT, source_sha256=UNIT_SHA, member=MEMBER, member_sha256=MEMBER_SHA,
                inclusive_ranges=[list(r) for r in RANGES], inputs=pins, **bindings(source),
                proof_acceptance=False, full_port_complete=False)
    if inputs is not None:
        if any(inputs.get(p, h) != h for p, h in pins.items()):
            raise ValueError('conflicting source pin')
        inputs.update(pins)
    return plan, source


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, help='local copy of the pinned release')
    parser.add_argument('--source', action='store_true')
    args = parser.parse_args()
    manifest, ml = prepare(archive=args.archive)
    if args.source:
        sys.stdout.buffer.write(ml)
    else:
        print(json.dumps(manifest, indent=2))
