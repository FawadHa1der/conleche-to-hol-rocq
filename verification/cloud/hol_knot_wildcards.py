"""Separate joined wildcard, arrow and negation tokens at reviewed HOL sites.

In this HOL lexer an underscore can consume the following symbolic token.
The OCaml code, comments, quoted strings and unrelated HOL text stay intact.
"""
import hashlib
import re

import hol_knot_sources as base
from hol_knot_sources import require


# Reviewed occurrences in all HOL literals, including local tactic arguments.
# The comma case in row 136 is the second component of a tuple pattern.
# Row 116 now uses two local matches in addition to four statement sites.
# Row 132 retains the eta definition. Its proof no longer repeats that match.
COUNTS = {112: 2, 113: 2, 115: 1, 116: 6, 118: 4, 119: 9, 120: 2, 121: 2,
          122: 2, 123: 2, 124: 4, 126: 1, 127: 1, 128: 1, 129: 2, 130: 3,
          131: 2, 132: 1, 133: 12, 136: 2}
SITE = re.compile(r'(?:(?<=\| )|(?<=\| ELam A body,))_->(?=[A-Za-z\n])')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def restore(data, positions):
    """Remove just the inserted spaces at recorded staged byte positions."""
    out = bytearray(data)
    for i in reversed(positions):
        require(i > 0 and out[i-1:i+3] == b'_ ->', 'wrong wildcard inverse')
        del out[i]
    return bytes(out)


def separate(data, order):
    text = data.decode('ascii')
    offsets = [lit.start() + site.start() + 1
               for lit in base.LITERAL.finditer(text) if lit[0].startswith(chr(96))
               for site in SITE.finditer(lit[0])]
    require(len(offsets) == COUNTS.get(order, 0), 'wrong wildcard count at row ' + str(order))
    positions = [pos + n for n, pos in enumerate(offsets)]
    staged = bytearray(data)
    for pos in positions:
        staged[pos:pos] = b' '
    require(restore(staged, positions) == data, 'non-reversible wildcard edit')
    return bytes(staged), positions


# Without spacing HOL reads the case arrow and negation as one operator.
PROJECTION = 'Source_cached_projection_reduction.SOURCE_INDEXED_PROJ_CERT'
ARROW = b'SOME(CICtor cv np nf)->~(source_peelPis('


def separate_negation(data):
    require(data.count(ARROW) == 1, 'wrong projection arrow count')
    offset = data.index(ARROW) + ARROW.index(b'~')
    require(any(lit[0].startswith(chr(96)) and lit.start() < offset < lit.end()
                for lit in base.LITERAL.finditer(data.decode('ascii'))),
            'projection arrow outside a HOL literal')
    staged = data[:offset] + b' ' + data[offset:]
    require(restore_negation(staged, offset) == data, 'non-reversible projection edit')
    return staged, offset


def restore_negation(data, offset):
    require(offset >= 2 and data[offset-2:offset+2] == b'-> ~', 'wrong projection inverse')
    return data[:offset] + data[offset+1:]


# The HOL lexer treats adjacent "." and "~" as one symbolic token.
# Name each binding to keep observer reconstruction independent of ML offsets.
DOT_NEGATIONS = {
    119: 'Source_cached_major_rescue.SOURCE_INDEXED_TOWER_SLOTS',
    124: 'Source_cached_iota_run.SOURCE_CACHED_IOTA_ARITY_DECLINE',
    125: 'Source_beta_chained_normalization.SOURCE_KNOT_ZERO_NEVER_CORES',
    126: 'Source_cached_core_spine.SOURCE_CACHED_WHNF_APP_UNGUARDED',
    134: 'Source_indexed_fast_prop.SOURCE_INDEXED_PROJECTION_NOT_POSITIVE',
    147: 'Source_actual_cached_block_former.SOURCE_ORIGINAL_SUM_TELE_FALLBACK',
}


def restore_dot(data, offset):
    require(offset >= 1 and data[offset-1:offset+2] == b'. ~', 'wrong dot inverse')
    return data[:offset] + data[offset+1:]


def separate_dot(data, order):
    name = DOT_NEGATIONS[order].split('.')[1]
    base.source_text(data, 'dot edit ' + name)
    text = data.decode('ascii')
    offsets = [m.start(3) + m[3].index('.~') + 1 for m in base.QUOTED.finditer(text)
               if m[1] == name and m[3].count('.~') == 1]
    require(len(offsets) == 1 and data.count(b'.~') == 1, 'wrong dot site ' + name)
    offset, = offsets
    require(any(lit[0].startswith(chr(96)) and lit.start() < offset < lit.end()
                for lit in base.LITERAL.finditer(text)), 'dot outside HOL literal')
    staged = data[:offset] + b' ' + data[offset:]
    require(restore_dot(staged, offset) == data, 'non-reversible dot edit')
    return staged, offset


def stage(plan, files):
    """Reconcile corrected ML literals with independently derived observer text."""
    groups = ('expected_exact_exports', 'expected_exact_declaration_bindings')
    for row in plan['ordered_sources']:
        unit, src = row['unit'], row['source']
        path = unit.lower() + '.ml'
        data = files[path]
        require(digest(data) == src.get('staged_sha256', src['sha256']), 'wrong input ' + unit)
        staged, offsets = separate(data, row['order'])
        if not offsets and row['order'] not in DOT_NEGATIONS:
            continue
        if 'staged_sha256' in src:
            src['tactic_sha256'] = src['staged_sha256']
        if row['order'] == 118:
            staged, src['negation_insertion'] = separate_negation(staged)
        if row['order'] in DOT_NEGATIONS:
            staged, src['dot_insertion'] = separate_dot(staged, row['order'])
        src['staged_sha256'] = digest(staged)
        if offsets:
            src['wildcard_insertions'] = offsets
        files[path] = staged
        quoted = base.QUOTED.findall(base.source_text(staged, unit)[0])
        observed = {name: q for name, _, q in quoted}
        expected = [binding for key in groups for binding in plan[key] if binding['unit'] == unit]
        require(len(observed) == len(quoted) == len(expected), 'wrong binding count ' + unit)
        for binding in expected:
            original = binding['quotation']
            require(digest(original.encode()) == binding['quotation_sha256'],
                    'wrong archived quotation ' + binding['name'])
            # Use the frozen plan's declaration or export, independently of ML offsets.
            repaired = original.replace('| _->', '| _ ->').replace('| ELam A body,_->', '| ELam A body,_ ->')
            if binding['name'] == PROJECTION:
                require(repaired.count(')->~(') == 1, 'unexpected projection quotation')
                repaired = repaired.replace(')->~(', ')-> ~(')
            if binding['name'] == DOT_NEGATIONS.get(row['order']):
                require(repaired.count('.~') == 1, 'unexpected dot quotation')
                repaired = repaired.replace('.~', '. ~')
            require(observed.get(binding['local_name']) == repaired,
                    'staged quotation differs from observer ' + binding['name'])
            if original != repaired:
                binding.update(historical_quotation=original,
                               historical_quotation_sha256=binding['quotation_sha256'],
                               quotation=repaired, quotation_sha256=digest(repaired.encode()))
