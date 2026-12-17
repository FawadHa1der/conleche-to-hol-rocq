"""Reversible, tactic-only staging at the two row 1393 cases eliminations.

This module deliberately leaves the inductive declaration alone. It cannot
resolve an error-type inference problem within new_inductive_definition.
"""
from hashlib import sha256
import re

from replay_hol_stage2 import require

UNIT = 'Source_actual_cached_committed_trace'
PREFIX = 'source_actual_cached_committed'
NAMES = tuple(PREFIX.upper() + '_' + n for n in ('ZERO', 'SUCCESSOR'))
UNITS = {1393: (UNIT, NAMES)}
ORIGINAL = {1393: 'e580d9fa45e404301975b17d864716630eae174f74a88f237f06d8ff57108713'}
STAGED = {1393: '0ad5795177e5379e8455dc8a7d49ca7fa45ed3e2866f529e4ed0b9e47a0a7d9b'}
QUOTES = {
    NAMES[0]: '75402669dff046ef7cf6b9c3dee32a1e2a4f07f9099fff60dced49a4e0825dd9',
    NAMES[1]: '0019dfada44b4882a24a8cf8f65040df177abaddd38d8d222461418c78663a89',
}
LAND = b'  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[source_actual_cached_committed_cases] THEN\n'


def edits(i):
    require(i in UNITS, 'unreviewed proof site')
    # In the zero elimination the impossible equality is 0 = SUC n.
    # In the successor elimination each occurrence of GoodB may have a
    # different unused error type. Reduce both using the polymorphic lemma.
    return [
        (b'  REWRITE_TAC[source_actual_cached_committed_cases;NOT_SUC] THEN MESON_TAC[PAIR]',
         LAND + b'  REWRITE_TAC[NOT_SUC;GSYM NOT_SUC] THEN MESON_TAC[PAIR]'),
        (b'  REWRITE_TAC[source_actual_cached_committed_cases;NOT_SUC;SUC_INJ;PAIR_EQ] THEN MESON_TAC[]',
         LAND + b'  REWRITE_TAC[NOT_SUC;SUC_INJ;PAIR_EQ;SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS] THEN MESON_TAC[]'),
    ]


def _substitute(i, data, inverse):
    src, dst = (STAGED, ORIGINAL) if inverse else (ORIGINAL, STAGED)
    require(i in UNITS and sha256(data).hexdigest() == src[i], 'unexpected committed source')
    changed = data
    for proof, (a, b) in zip(UNITS[i][1], edits(i), strict=True):
        before, after = (b, a) if inverse else (a, b)
        anchor = ('let ' + proof + ' = prove').encode()
        require(changed.count(anchor) == changed.count(before) == 1 and after not in changed
                and not any(s in a + b for s in (b'\x60', b';;')), 'wrong cases edit')
        start = changed.index(anchor)
        end = changed.index(b';;', start)
        site = changed[start:end]
        quoted = re.findall(rb'\x60([^\x60]*)\x60', site)
        require(len(quoted) == 1 and sha256(quoted[0]).hexdigest() == QUOTES[proof]
                and site.endswith(before + b')'), 'wrong theorem or proof body')
        changed = changed.replace(before, after)
    require(sha256(changed).hexdigest() == dst[i] and
            re.findall(rb'\x60[^\x60]*\x60', changed) == re.findall(rb'\x60[^\x60]*\x60', data),
            'unapproved staged bytes or changed HOL quotation')
    return changed


def restore(i, data):
    return _substitute(i, data, True)


def repair(i, data):
    staged = _substitute(i, data, False)
    require(restore(i, staged) == data, 'cases substitution is not reversible')
    return staged


def changes():
    return dict(source_changes=1, statements_changed=0, changed_modules=[UNIT],
                tactic_changes=list(NAMES), original_source_sha256={UNIT: ORIGINAL[1393]},
                staged_source_sha256={UNIT: STAGED[1393]})
