#!/usr/bin/env python3
"""Pure, unauthenticated compiled/reference diagnostics; never launches a command.

The frozen protocol is a byte-pinned dependency, not edited by this module.
Resource stops are optional caller-supplied *outer receipt* observations, not
inferred from stderr or exit 137. A future independent auditor must authenticate
them, the raw outcomes, complete inputs, and successful outer cleanup. Omitting
a stop here cannot authenticate a run. Unknown/malformed observations fail shut.

Upstream stage/kind labels are retained for ordinary outcomes. Equal timeouts
and memouts are failures. Generic native `error` retains upstream's weak
`agree-reject (L aborts)` diagnostic and an explicit claims-nothing flag; it is
not a reject/decline theorem. The shipped expected-134 label is diagnostic only.
"""
import sys
sys.dont_write_bytecode = True
from collections import Counter
from hashlib import sha256
import importlib.util
from pathlib import Path
import re

PROTOCOL_SHA256 = 'f6ae07ce209123cdcf7daf26965cd8810f33b6d4694a730616f7d65e9b20f73c'
SOURCE_SHA256 = {
    'main.c': '5a2cf3d88c14d7f1e3053eb2b81263b41495c901b762564af752d1e083bddbbf',
    'scripts/e2e.py': '87138ee93516d0ea6ec78dc90753c6f534b35f49e0815dd26f5eafbeb7cf6209',
    'ConAgua/E2E/Ref.lean': 'c33abaf3c2fd7657bfaa518c37a65cb736407dfaeeb2a394b332d71cb0a6ad9f',
}
_path = Path(__file__).with_name('native_followon_protocol_v1.py')
_bytes = _path.read_bytes()
if sha256(_bytes).hexdigest() != PROTOCOL_SHA256:
    raise ValueError('frozen protocol byte identity differs')
# Execute exactly the bytes just hashed, avoiding a second path read.
_spec = importlib.util.spec_from_file_location('native_followon_frozen_protocol', _path)
p = importlib.util.module_from_spec(_spec)
exec(compile(_bytes, str(_path), 'exec'), p.__dict__)

RESOURCE_STOPS = frozenset(('memout', 'oom', 'reserve', 'outer_timeout', 'process_escape', 'cleanup_failure'))
DIAGNOSTIC_PASSING = frozenset(('agree-accept', 'agree-reject', 'agree-reject (L aborts)', 'agree-decline'))
EXPECTED_CODES = frozenset((0, 1, 2, 3, 124, 134))
ACCEPT_WORD = 0x414343455054


def _scope():
    return {'actual_evidence_authenticated': False, 'execution_authorization': False,
            'ready': False, 'proof_acceptance': False, 'full_port_complete': False}


def _parsed(outcome, *, stage='', ordinary=False, issue=None, consistent=None,
            printed=None, code=None, resource_stop=None):
    return {'outcome': outcome, 'stage': stage, 'ordinary_verdict': ordinary,
            'hard_failure': issue is not None, 'issue': issue,
            'printed_verdict': printed, 'actual_return_code': code,
            'printed_exit_consistent': consistent, 'resource_stop': resource_stop}


def _primitive(raw, role, resource_stop):
    if resource_stop is not None and (type(resource_stop) is not str or resource_stop not in RESOURCE_STOPS):
        return _parsed('malformed-outcome', issue='unknown outer resource/cleanup observation')
    try:
        kind, code = p.validate_outcome(raw)
        p.require(raw['timeout_seconds'] == (60 if role == 'native' else 120),
                  'declared diagnostic timeout profile differs')
    except (ValueError, TypeError, KeyError, OverflowError) as exc:
        return _parsed('malformed-outcome', issue=str(exc), resource_stop=resource_stop)
    if resource_stop is not None:
        return _parsed(resource_stop, issue='outer resource/cleanup failure', code=code, resource_stop=resource_stop)
    if kind == 'fixture_timeout':
        return _parsed('timeout', issue='fixture timer fired', code=code)
    if kind == 'signal' or code not in (0, 1, 2, 3):
        return _parsed('crash', issue='signal or abnormal primitive exit', code=code)
    return None


def _single_line(text):
    # Accept one optional final LF, not strip(): padding or extra output is data.
    line = text[:-1] if text.endswith('\n') else text
    if not line or any(c in line for c in ('\n', '\r', '\x00', '\v', '\f', '\x85', '\u2028', '\u2029')):
        return None
    return line


def native_outcome(raw, resource_stop=None):
    """Check main.c:84-94 output against the actual primitive exit, strictly."""
    abnormal = _primitive(raw, 'native', resource_stop)
    if abnormal is not None:
        return abnormal
    code, line = raw['return_code'], _single_line(raw['stdout'])
    if line is None:
        return _parsed('unknown-print', issue='missing or multiple native verdict lines', code=code)
    if re.match(r'(?:missing|stub|stubs)\b', line):
        return _parsed('missing', issue='missing/stub output is not emitted by pinned main.c', printed=line, code=code)
    expected, outcome, stage = None, None, ''
    if line == 'accept':
        expected, outcome = 0, 'accept'
    elif line == 'exhausted':
        expected, outcome = 3, 'exhausted'
    elif (match := re.fullmatch(r'ok (0|[1-9][0-9]*)', line)):
        digits = match.group(1)
        if len(digits) > 20 or int(digits) >= 2**64 or int(digits) == ACCEPT_WORD:
            return _parsed('unknown-print', issue='impossible main.c ok word', printed=line, code=code)
        expected = 3
        outcome = 'reject-front' if digits == '1' else 'ok-other ' + digits
        stage = 'line' if digits == '1' else ''
    else:
        for text, status, exit_code in (('rejected', 'reject-abort', 1), ('declined', 'decline-abort', 2), ('error', 'error', 3)):
            if line == text or line.startswith(text + ': '):
                expected, outcome, stage = exit_code, status, 'abort'
                break
    if expected is None:
        return _parsed('unknown-print', issue='unrecognized native printed verdict', printed=line, code=code)
    if code != expected:
        return _parsed('print-exit-contradiction', issue='native printed verdict contradicts actual exit',
                       consistent=False, printed=line, code=code)
    issue = 'checker resources exhausted' if outcome == 'exhausted' else (
        'unexpected successful return word' if outcome.startswith('ok-other ') else None)
    return _parsed(outcome, stage=stage, ordinary=issue is None, issue=issue,
                   consistent=True, printed=line, code=code)


def reference_outcome(raw, resource_stop=None):
    """Ref.lean:55-64 emits one verdict whose number equals its actual exit."""
    abnormal = _primitive(raw, 'reference', resource_stop)
    if abnormal is not None:
        return abnormal
    code, line = raw['return_code'], _single_line(raw['stdout'])
    match = None if line is None else re.fullmatch(r'verdict ([0-3]) (.*)', line)
    if match is None:
        return _parsed('unknown-print', issue='reference must emit one exact canonical verdict line', printed=line, code=code)
    if int(match.group(1)) != code:
        return _parsed('print-exit-contradiction', issue='reference printed verdict contradicts actual exit',
                       consistent=False, printed=line, code=code)
    detail = match.group(2)
    if code == 0 and re.fullmatch(r'accepted (0|[1-9][0-9]*) declarations', detail) is None:
        return _parsed('unknown-print', issue='impossible Ref.lean acceptance message', printed=line, code=code)
    stage = 'line' if re.search(r'\(line \d+\)', detail) else ('decl' if '(declaration' in detail else '')
    return _parsed(p.VERDICTS[code], stage=stage, ordinary=True,
                   consistent=True, printed=line, code=code)


def _ordinary_class(lo, ref, where):
    """Exact ordinary branch ordering of pinned e2e.py:588-606."""
    racc = ref == 'accept'
    if lo == 'accept':
        return 'agree-accept' if racc else 'DISAGREE-accept'
    if lo == 'reject-front':
        if racc:
            return 'DISAGREE-reject'
        return 'agree-reject' if where == 'line' else 'agree-reject, stage differs'
    if lo in ('reject-abort', 'decline-abort'):
        kind = 'reject' if lo == 'reject-abort' else 'decline'
        if racc:
            return 'DISAGREE-reject' if kind == 'reject' else 'l-decline'
        if ref in ('reject', 'decline') and ref != kind:
            return 'DISAGREE-kind'
        if kind == 'decline':
            return 'agree-decline'
        return 'agree-reject, stage differs' if where == 'line' else 'agree-reject'
    if lo == 'error':
        return 'l-error' if racc else 'agree-reject (L aborts)'
    return 'DISAGREE-other'


def classify_pair(native_raw, reference_raw, *, native_resource_stop=None,
                  reference_resource_stop=None, expected_exit=None):
    """Classify one unauthenticated check/check_np pair; no execution authority.

    `expected_exit` is an annotation, never an oracle for either reference mode.
    `resource_stop` must come from a future independent outer receipt audit;
    'memout' is not inferred from child text, signal, or shell-like exit codes.
    Unknown extra raw fields are not copied or used to override computed flags.
    """
    p.require(expected_exit is None or (type(expected_exit) is int and expected_exit in EXPECTED_CODES),
              'invalid diagnostic shipped expectation')
    native = native_outcome(native_raw, native_resource_stop)
    reference = reference_outcome(reference_raw, reference_resource_stop)
    lo, ref = native['outcome'], reference['outcome']
    failures = [{'role': role, 'outcome': parsed['outcome'], 'reason': parsed['issue']}
                for role, parsed in (('native', native), ('reference', reference)) if parsed['hard_failure']]
    if lo == ref and lo in ('timeout', 'memout'):
        classification = 'both-' + lo
    elif native['hard_failure']:
        classification = 'missing' if lo == 'missing' else ('DISAGREE-other' if lo.startswith('ok-other ') else 'l-' + lo)
    elif reference['hard_failure']:
        classification = 'ref-' + ref
    else:
        classification = _ordinary_class(lo, ref, reference['stage'])
    passed = not failures and classification in DIAGNOSTIC_PASSING
    ordinary = native['ordinary_verdict'] and reference['ordinary_verdict']
    native_kind = {'accept': 'accept', 'reject-abort': 'reject', 'decline-abort': 'decline', 'error': 'error'}.get(lo)
    return {'schema': 'native-followon-pair-classification-v1', 'classification': classification,
            'diagnostic_pass': passed, 'comparison_failed': not passed, 'failures': failures,
            'stage_differs': classification == 'agree-reject, stage differs',
            'reject_decline_kind_conflict': classification == 'DISAGREE-kind',
            'acceptance_disagreement': ordinary and ((lo == 'accept') != (ref == 'accept')),
            'exact_kind_match': ordinary and native_kind is not None and native_kind == ref,
            'nonaccept_only_agreement': passed and classification != 'agree-accept',
            'native_error_claims_nothing': lo == 'error',
            'shipped_expected_exit_diagnostic_only': expected_exit,
            'expected_134_diagnostic_only': expected_exit == 134,
            'native': native, 'reference': reference, **_scope()}


def classify_comparison_rows(catalogue, rows):
    """Require all 2,724 unique raw rows and classify 1,362 pairs.

    Structural catalogue validation is not byte authentication; callers must use
    the frozen protocol's read_pinned_catalogue and separately audit all actual
    evidence. Complete synthetic rows are useful tests, not accepted runs.
    Structural/mode/coverage errors raise ValueError. Bad raw observations become
    per-pair failures so their complete diagnostic inventory can be preserved.
    """
    _, logical, expected = p.validate_catalogue(catalogue)
    p.require(type(rows) is list, 'comparison rows must be a list')
    indexed = {}
    for row in rows:
        p.require(type(row) is dict, 'comparison row must be an object')
        fid, entry, role = (row.get(k) for k in ('fixture_id', 'entry', 'role'))
        p.require(all(type(x) is str for x in (fid, entry, role)), 'comparison identities must be strings')
        key = fid, entry, role
        p.require(fid in logical and entry in ('check', 'check_np') and role in ('native', 'reference') and key not in indexed,
                  'duplicate/unexpected comparison key')
        p.require(type(row.get('pin_variants')) is int and row['pin_variants'] == 3 and row.get('cache_hit') is False,
                  'wrong pins or reused outcome')
        p.require(row.get('no_prelude') is ((entry == 'check_np') if role == 'reference' else None),
                  'comparison reference/native mode differs')
        p.require('raw' in row, 'raw observation missing')
        indexed[key] = row
    wanted = {(fid, entry, role) for fid in logical for entry in ('check', 'check_np') for role in ('native', 'reference')}
    p.require(set(indexed) == wanted and len(indexed) == 2724, 'broader raw coverage incomplete')
    results = []
    for fid in catalogue['broader_upstream_fixture_order']:
        for entry in ('check', 'check_np'):
            native, reference = (indexed[fid, entry, role] for role in ('native', 'reference'))
            exp = expected[fid]['expected_exit'] if fid in expected else None
            result = classify_pair(native['raw'], reference['raw'], expected_exit=exp,
                                   native_resource_stop=native.get('resource_stop'),
                                   reference_resource_stop=reference.get('resource_stop'))
            results.append({'fixture_id': fid, 'entry': entry, **result})
    return {'schema': 'native-followon-comparison-classification-v1',
            'fixture_ids': len(logical), 'entry_rows': len(results), 'raw_outcomes': len(indexed),
            'unlabelled_fixture_ids': sorted(set(logical) - set(expected)),
            'classification_counts': dict(sorted(Counter(r['classification'] for r in results).items())),
            'diagnostic_pass_rows': sum(r['diagnostic_pass'] for r in results),
            'diagnostic_failed_rows': sum(r['comparison_failed'] for r in results),
            'rows': results, 'semantic_result_classification_performed': True,
            'source_semantics_sha256': dict(SOURCE_SHA256), 'protocol_sha256': PROTOCOL_SHA256,
            'runtime_or_actual_audit_implemented': False, **_scope()}


if __name__ == '__main__':
    raise SystemExit('Pure classifier only: no runtime launcher or authenticated actual evidence.')
