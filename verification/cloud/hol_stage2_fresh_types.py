"""Independently verify the parser-generated type names in the Linux HOL replay."""
import re

from hol_stage2_linux_audit_v1 import _term, require, validate_full_state

ELIGIBLE = {
    'Source_cached_control.SOURCE_CACHED_WITH_EAGER_RUN',
    'Source_hoist_walk.SOURCE_H_MARK_LENGTH',
    'Source_hoist_measure.SOURCE_H_SKIP_MEASURE',
    'Source_shift_iota_lists.SOURCE_DEPTH_IOTA_INDICES',
    'Source_hoist_walk.SOURCE_H_MEASURE',
    'Source_hoist_walk.SOURCE_H_AT',
    'Source_hoist_walk.SOURCE_H_MARK',
}
MARKER = 'CLOUD_HOL_TYPE_RENAME'


def rename(tree, src, dst):
    """Substitute in type nodes only, preserving every other node."""
    require(src != dst and all(re.fullmatch(r'\?[0-9]+', s) for s in (src, dst)),
            'expected two distinct generated type variable names')
    found = set()

    def visit(node):
        if not isinstance(node, tuple):
            return node
        if len(node) == 2 and node[0] == 'var' and node[1].startswith('?'):
            found.add(node[1])
            return ('var', dst)
        return tuple(visit(child) for child in node)

    result = visit(tree)
    require(found == {src}, 'expected exactly one generated type variable')
    return result


def check_fresh_types(text, terminal, report):
    """Compare each raw parse to both the normalized expectation and kernel term."""
    state = validate_full_state(terminal)
    rows = {row['name']: row for key in ('exports', 'declarations') for row in report[key]}

    def decode(raw):
        return _term(raw, state['types'], state['constants'], 0)['alpha']

    changes = {}
    for line in text.splitlines():
        if MARKER not in line:
            continue
        label, name, src, dst, raw = line.split('\t')
        require(label == MARKER and name in ELIGIBLE and name not in changes,
                'unexpected generated-type record')
        parsed = decode(raw)
        expected = decode(rows[name]['expected']['hex'])
        actual = decode(rows[name]['actual']['hex'])
        require(rename(parsed, src, dst) == expected == actual and rename(actual, dst, src) == parsed,
                'type renaming does not preserve the full typed term: ' + name)
        changes[name] = {'parse': src, 'kernel': dst, 'original_hex': raw}
    require(changes.keys() == ELIGIBLE, 'unexpected generated-type coverage')
    return changes
