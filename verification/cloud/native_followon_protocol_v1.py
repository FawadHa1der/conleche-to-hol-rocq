#!/usr/bin/env python3
"""Pure metadata/count/outcome contract for the future serial native harness.

This module cannot launch commands, create attempts, extract fixtures or accept
actual evidence. Its functions classify supplied data only. A separately
reviewed coordinator/auditor must authenticate raw files, runner receipts,
prerequisite chains and live source/tool inventories before using these rules.
No function in this module confers execution or proof acceptance.
"""
import sys
sys.dont_write_bytecode = True
from collections import Counter
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re

CATALOGUE_SHA = 'e1fcff44fde168e54f0b2831208f265182dc35cd1f705c650bfe2014fd71e962'
CONLECHE_AUDIT_SHA = 'dc47974c33cfb44251816e1a193ebdce24bf6e436cad4f1021fd2e40c06a5af0'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
WORKER_SHA = 'f858d008d70dd93310332ecf31040f1ac9b18c3e8d22e1cbef8e898c65c4af88'
CORE_PLAN_SHA = 'd6f9aae51ddb4b3b84d184cdbec306ca98c8e6dc3b4114b46ece6f455953ec28'
AUDITOR_SHA = {'conleche': 'df7e701cee75170e43471118bd8307778a8b910861f3453c219cb3e6225e62dc',
               'conagua': 'd6822f2384f38d50c82b0cfd4e1c4ac2da865e3a7f455fbb20d65b0cd226798c'}
TARGETS = {'conleche': ['ConLecheBase', 'ConLecheModel', 'ConLecheCaps', 'ConLecheComplete', 'con-leche'],
           'conagua': ['ConAgua', 'ConAguaAsm', 'ConLeche', 'ConRonArena', 'ConRonBridge']}
LOOPS = {'e2e/whnf_core_loop.ndjson', 'e2e/whnf_delta_loop.ndjson'}
ABNORMAL = 'e2e/stack_fuel_offset.ndjson'
HASH = re.compile(r'[0-9a-f]{64}')
VERDICTS = {0: 'accept', 1: 'reject', 2: 'decline', 3: 'error'}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha_bytes(raw):
    require(type(raw) is bytes, 'raw bytes required')
    return hashlib.sha256(raw).hexdigest()

def digest(value):
    require(type(value) is str and HASH.fullmatch(value) is not None, 'lowercase SHA256 required')
    return value

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def numeric(text):
        value = float(text)
        require(math.isfinite(value), 'nonfinite JSON number')
        return value
    return json.loads(raw, object_pairs_hook=pairs, parse_float=numeric,
                      parse_constant=lambda _: require(False, 'nonfinite JSON constant'))

def relative_path(value):
    require(type(value) is str and bool(value) and '\\' not in value and '\x00' not in value, 'invalid relative path')
    p = PurePosixPath(value)
    require(bool(p.parts) and not p.is_absolute() and str(p) == value and all(x not in ('', '.', '..') for x in p.parts),
            'noncanonical/escaping relative path')
    return value

def unique_rows(rows, key):
    require(type(rows) is list, 'rows must be a list')
    result = {}
    for row in rows:
        require(type(row) is dict and key in row, 'missing row key')
        name = row[key]
        require(type(name) is str and name not in result, 'duplicate or nonstring row key')
        result[name] = row
    return result

def validate_catalogue(catalogue):
    require(catalogue.get('schema') == 'native_followon_fixture_catalogue_v1', 'catalogue schema')
    require(catalogue.get('fixture_revision') == '0d2f467bbe576f21e42ea861d246abef718f1c13', 'fixture pin')
    physical = unique_rows(catalogue['physical_entries'], 'inventory_path')
    logical = unique_rows(catalogue['logical_streams'], 'fixture_id')
    expected = unique_rows(catalogue['expected_fixture_rows'], 'fixture_id')
    archive = unique_rows(catalogue['archive_members'], 'fixture_id')
    require(len(physical) == 810 and len(logical) == 681 and len(expected) == 634 and len(archive) == 182,
            'catalogue cardinality mismatch')
    for path, row in physical.items():
        relative_path(path)
        digest(row['source_sha256_from_inventory'])
    require(Counter(r.get('kind') for r in physical.values()) ==
            {'direct_fixture_stream_source':499, 'arena_fixture_archive':1, 'expectation_map':2, 'excluded_or_support':308},
            'physical source classification differs')
    require({n for n,r in physical.items() if r['kind']=='expectation_map'} == {'e2e-expected.txt','arena-expected.txt'} and
            {n for n,r in physical.items() if r['kind']=='arena_fixture_archive'} == {'arena/lean-arena-tests.tar.gz'},
            'archive/expectation source identity differs')
    for fid, row in logical.items():
        relative_path(fid)
        require(fid.endswith('.ndjson') and row['suite'] in ('e2e', 'arena') and fid.startswith(row['suite']+'/'),
                'wrong logical suite/name')
        path = relative_path(row['source_inventory_path'])
        require(path in physical and row['source_sha256_from_inventory'] == physical[path]['source_sha256_from_inventory'],
                'logical source not in inventory')
        require(row['has_pinned_expectation'] is (fid in expected), 'logical expectation flag')
        if fid in expected:
            code = expected[fid]['expected_exit']
            require(type(code) is int and code in (0, 1, 2, 3, 124, 134), 'unexpected expectation code')
            require(type(row['expected_exit']) is int and row['expected_exit'] == code, 'expectation differs')
        else:
            require(row['expected_exit'] is None, 'unlabelled stream has expectation')
        if row['source_kind'] == 'archive_member':
            member = relative_path(row['archive_member_path'])
            require(fid == 'arena/'+member and fid in archive and archive[fid]['member_type'] == 'regular', 'arena member mismatch')
            require(physical[path]['kind'] == 'arena_fixture_archive', 'archive stream incorrectly classified')
        else:
            require(row['source_kind'] in ('direct_plain', 'direct_gzip'), 'unknown source kind')
            require(fid == (path[:-3] if row['source_kind'] == 'direct_gzip' else path), 'direct source ID mismatch')
            require(physical[path]['kind'] == 'direct_fixture_stream_source', 'direct stream incorrectly classified')
    require(set(archive) == {n for n,r in logical.items() if r['source_kind'] == 'archive_member'}, 'archive coverage mismatch')
    require(set(expected) <= set(logical), 'expected stream missing')
    require(Counter(n.split('/')[0] for n in expected) == {'e2e': 496, 'arena': 138}, 'expected suite counts')
    require(Counter(n.split('/')[0] for n in logical) == {'e2e': 499, 'arena': 182}, 'broader suite counts')
    require(Counter(r['expected_exit'] for r in expected.values()) == {0: 406, 1: 186, 2: 35, 3: 4, 124: 2, 134: 1}, 'expected verdict counts')
    require({n for n,r in expected.items() if r['expected_exit'] == 124} == LOOPS and
            {n for n,r in expected.items() if r['expected_exit'] == 134} == {ABNORMAL}, 'special expectation identities')
    require(set(catalogue['unlabelled_fixture_ids']) == set(logical)-set(expected) and len(catalogue['unlabelled_fixture_ids']) == 47,
            'unlabelled coverage differs')
    order = catalogue['broader_upstream_fixture_order']
    require(type(order) is list and len(order) == len(set(order)) == 681 and set(order) == set(logical), 'broader order incomplete')
    return physical, logical, expected

def read_pinned_catalogue(path=None):
    path = Path(path) if path is not None else Path(__file__).with_name('native-followon-fixture-catalogue-v1.json')
    raw = path.read_bytes()
    require(sha_bytes(raw) == CATALOGUE_SHA, 'catalogue bytes changed')
    result = strict_json(raw)
    validate_catalogue(result)
    return result

def check_prerequisite_summaries(anchors):
    """Check externally pinned audit bytes only; does NOT re-audit their chains.

    anchors maps exactly conleche/conagua to {sha256, raw}. Missing conagua
    fails here. No mutation is possible before or after failure. Future runtime
    code must additionally revalidate actual audit chains and live inventories.
    """
    require(type(anchors) is dict and set(anchors) == {'conleche', 'conagua'}, 'both completed audit anchors required')
    checked = {}
    for phase in ('conleche', 'conagua'):
        item = anchors[phase]
        require(type(item) is dict and set(item) == {'sha256', 'raw'}, 'exact audit anchor shape required')
        digest(item['sha256'])
        require(sha_bytes(item['raw']) == item['sha256'], 'audit anchor byte mismatch')
        if phase == 'conleche':
            require(item['sha256'] == CONLECHE_AUDIT_SHA, 'standalone conleche audit anchor differs')
        audit = strict_json(item['raw'])
        require(audit.get('schema') == ('native_conleche_completed_phase_audit_v2' if phase == 'conleche' else 'native_conagua_completed_phase_audit_v1'), 'wrong actual audit schema')
        require(audit.get('status') == 'completed_build_integrity_verified_no_warnings' and
                audit.get('warning_review_complete') is True and audit.get('warnings') == [] and audit.get('raw_log_warning_lines') == [], 'audit not fully warning-reviewed')
        require(audit.get('proof_acceptance') is False and audit.get('full_port_complete') is False, 'audit exceeds scope')
        require(audit.get('worker_sha256') == WORKER_SHA and audit.get('runner_sha256') == RUNNER_SHA and
                audit.get('plan_sha256') == CORE_PLAN_SHA and audit.get('review_script_sha256') == AUDITOR_SHA[phase], 'audit control identity differs')
        require(audit.get('exact_default_targets') == TARGETS[phase] and audit.get('fresh_traces_and_no_build_rehash_command_checked') is True,
                'actual default targets/freshness incomplete')
        for field in ('receipt_sha256', 'phase_sha256', 'artifacts_sha256'):
            digest(audit[field])
        if phase == 'conagua':
            require(audit.get('kraken_sources_manifest_and_outputs_checked') is True and audit.get('cold_cache_layout_checked') is True,
                    'conagua package/cache checks incomplete')
        checked[phase] = item['sha256']
    return {'audit_summary_hashes': checked, 'actual_chain_revalidated': False, 'execution_authorization': False,
            'ready': False, 'proof_acceptance': False, 'full_port_complete': False}

def validate_outcome(raw):
    """Primitive/raw data shape only, not an authenticated runner audit."""
    require(type(raw) is dict, 'raw outcome object required')
    required = {'termination', 'return_code', 'signal', 'timer_fired', 'stdout', 'stderr', 'elapsed_seconds', 'timeout_seconds'}
    require(required <= set(raw), 'incomplete raw outcome')
    require(type(raw['return_code']) is int, 'primitive integer return code required')
    require(type(raw['timer_fired']) is bool, 'primitive timer flag required')
    for name in ('elapsed_seconds', 'timeout_seconds'):
        value = raw[name]
        require(type(value) in (int, float) and math.isfinite(value) and value >= 0, 'invalid outcome time')
    require(raw['timeout_seconds'] > 0, 'positive timeout required')
    require(type(raw['stdout']) is str and type(raw['stderr']) is str, 'raw decoded stdout/stderr required')
    kind, code, sig = raw['termination'], raw['return_code'], raw['signal']
    require(kind in ('exited', 'signal', 'fixture_timeout'), 'unknown termination')
    if kind == 'exited':
        require(code >= 0 and code <= 255 and sig is None and raw['timer_fired'] is False, 'inconsistent normal exit')
    else:
        require(type(sig) is int and 1 <= sig <= 64 and code == -sig, 'inconsistent process signal')
        require(raw['timer_fired'] is (kind == 'fixture_timeout'), 'signal/timer mismatch')
        if kind == 'fixture_timeout':
            require(sig in (9, 15) and raw['elapsed_seconds'] >= raw['timeout_seconds'], 'unsupported or premature timeout')
    return kind, code

def expected_timeout(fid, expected):
    require(type(expected) is int and expected in (0, 1, 2, 3, 124, 134), 'expectation code required')
    require((fid in LOOPS) == (expected == 124) and (fid == ABNORMAL) == (expected == 134), 'special expectation does not match ID')
    return 10 if fid in LOOPS else (900 if fid == ABNORMAL else 300)

def classify_expected(fid, expected, raw):
    kind, code = validate_outcome(raw)
    require(raw['timeout_seconds'] == expected_timeout(fid, expected), 'expected fixture timeout profile differs')
    if kind == 'fixture_timeout':
        classification = 'expected_timeout_observed' if expected == 124 else 'TIMEOUT'
    elif kind == 'signal' or code not in VERDICTS:
        classification = 'CRASH'
    elif code == 0:
        classification = 'agree_accept' if expected == 0 else 'UNSOUND'
    else:
        classification = 'INCOMPLETE' if expected == 0 else 'agree_nonaccept'
    # Do not expand raw: a supplied classification/pass field must not override us.
    return {'fixture_id': fid, 'expected_exit': expected, 'actual_return_code': code,
            'termination': kind, 'classification': classification,
            'observed_verdict': VERDICTS.get(code) if kind == 'exited' else None,
            'abnormal_reference_expectation': expected == 134,
            'ordinary_verdict_agreement': classification in ('agree_accept', 'agree_nonaccept'),
            'documented_timeout_observation': classification == 'expected_timeout_observed',
            'actual_evidence_authenticated': False, 'proof_acceptance': False, 'full_port_complete': False}

def reference_verdict(raw):
    kind, code = validate_outcome(raw)
    if kind != 'exited':
        return {'verdict': kind, 'stage': '', 'ordinary_verdict': False}
    require(code in VERDICTS, 'reference abnormal exit is not a verdict')
    lines = [line for line in raw['stdout'].splitlines() if re.match(r'\s*verdict\b', line)]
    require(len(lines) == 1, 'reference must print one unambiguous verdict')
    match = re.fullmatch(r'verdict ([0-3]) (.*)', lines[0])
    require(match is not None and int(match.group(1)) == code, 'reference print/exit contradiction')
    detail = match.group(2)
    where = 'line' if re.search(r'\(line \d+\)', detail) else ('decl' if '(declaration' in detail else '')
    return {'verdict': VERDICTS[code], 'stage': where, 'ordinary_verdict': True}

def check_expected_rows(catalogue, rows):
    _, _, expected = validate_catalogue(catalogue)
    observed = unique_rows(rows, 'fixture_id')
    require(set(observed) == set(expected), '634 expected IDs missing/extra')
    results = []
    for fid, expectation in expected.items():
        row = observed[fid]
        require(row.get('entry') == 'checker' and row.get('cache_hit') is False, 'wrong entry or reused fixture outcome')
        results.append(classify_expected(fid, expectation['expected_exit'], row['raw']))
    counts = dict(Counter(row['classification'] for row in results))
    return {'rows': results, 'class_counts': counts, 'raw_count': len(results),
            'unexpected_result_count': sum(n for name,n in counts.items() if name not in ('agree_accept', 'agree_nonaccept', 'expected_timeout_observed')),
            'ordinary_verdict_agreement_count': sum(r['ordinary_verdict_agreement'] for r in results),
            'documented_timeout_observation_count': sum(r['documented_timeout_observation'] for r in results),
            'actual_evidence_authenticated': False, 'execution_authorization': False, 'ready': False,
            'proof_acceptance': False, 'full_port_complete': False}

def check_reference_coverage(catalogue, rows):
    """Check 2724 unique supplied outcomes/modes; does not compare semantics."""
    _, logical, expected = validate_catalogue(catalogue)
    require(type(rows) is list, 'reference rows must be a list')
    seen = set()
    for row in rows:
        require(type(row) is dict, 'reference row must be an object')
        key = (row.get('fixture_id'), row.get('entry'), row.get('role'))
        require(key[0] in logical and key[1] in ('check', 'check_np') and key[2] in ('native', 'reference') and key not in seen,
                'duplicate/unexpected comparison key')
        require(type(row.get('pin_variants')) is int and row['pin_variants'] == 3 and row.get('cache_hit') is False,
                'wrong pins or reused reference outcome')
        if key[2] == 'reference':
            require(row.get('no_prelude') is (key[1] == 'check_np'), 'reference prelude mode differs')
            require(row['raw'].get('timeout_seconds') == 120, 'reference timeout profile differs')
            reference_verdict(row['raw'])
        else:
            require(row.get('no_prelude') is None, 'native mode uses entry symbol, not reference option')
            require(row['raw'].get('timeout_seconds') == 60, 'native diagnostic timeout profile differs')
            validate_outcome(row['raw'])
        seen.add(key)
    wanted = {(fid, entry, role) for fid in logical for entry in ('check', 'check_np') for role in ('native', 'reference')}
    require(seen == wanted and len(seen) == 2724, 'broader raw coverage incomplete')
    return {'fixture_ids': len(logical), 'entry_rows': 1362, 'raw_outcomes': len(seen), 'unlabelled_fixture_ids': sorted(set(logical)-set(expected)),
            'semantic_result_classification_performed': False, 'declared_timeout_profiles_checked': True, 'actual_evidence_authenticated': False,
            'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False}

def sample_ids(catalogue, decompressed_sizes, count):
    _, logical, _ = validate_catalogue(catalogue)
    require(type(count) is int and count in (12, 24), 'only pinned interpreter/differential sample sizes supported')
    require(type(decompressed_sizes) is dict and set(decompressed_sizes) == set(logical), 'all decompressed sizes required')
    require(all(type(v) is int and v >= 0 for v in decompressed_sizes.values()), 'invalid decompressed size')
    ordered = catalogue['broader_upstream_fixture_order']
    eligible = [fid for fid in ordered if decompressed_sizes[fid] <= 20000]
    require(len(eligible) >= count, 'insufficient distinct eligible fixtures')
    chosen = {eligible[i * len(eligible) // count] for i in range(count)}
    require(len(chosen) == count, 'sample count shrank')
    return {'selected': [fid for fid in ordered if fid in chosen],
            'excluded': {fid: 'over_20000_decompressed_bytes' if decompressed_sizes[fid] > 20000 else 'outside_deterministic_spread_sample'
                         for fid in ordered if fid not in chosen},
            'scope': 'sampled diagnostic, not exhaustive', 'actual_evidence_authenticated': False}

if __name__ == '__main__':
    raise SystemExit('This is a pure contract library, not an executable native harness. Con-agua actual audit and reviewed runtime implementation are still required.')
