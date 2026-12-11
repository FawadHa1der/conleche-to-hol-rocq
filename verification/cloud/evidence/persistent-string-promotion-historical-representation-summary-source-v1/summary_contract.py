"""Pure evidence-contract checks for the fixed provider09 completed summaries.

No filesystem, payload hashing, provider calls, ownership, or acceptance issuance.
The caller authenticates the physical map and size census independently. Passing
these checks does not establish that any provider or payload operation occurred.
Private policy-parameterized helpers exist only for small fictional source tests.
"""
import hashlib
import json
import re
from pathlib import PurePosixPath

POLICY_SHA256 = 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'
PROVIDER_SHA256 = 'b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'
PHASE_MODES = {
    'prepare-only': ('materializer.prepare',),
    'prepare+validate': ('materializer.prepare', 'materializer.validate'),
    'guard-only': ('guard.validate',),
}
INDEX_BYTES = 16777216
WORK_BYTES = 50331648
FIXED_POST_DERIVED_BYTES = 132759064
TOTAL_BYTES = 2147483648
MAX_FILES = 16384
MAX_LEAF_BYTES = 268435456


def _need(condition, message):
    if not condition:
        raise ValueError(message)


def _same(actual, expected):
    if type(actual) is not type(expected):
        return False
    if type(expected) is dict:
        return actual.keys() == expected.keys() and all(
            type(k) is str and _same(actual[k], value)
            for k, value in expected.items())
    if type(expected) is list:
        return len(actual) == len(expected) and all(
            _same(a, b) for a, b in zip(actual, expected))
    return actual == expected


def _canon(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      allow_nan=False).encode()


def _sha(raw):
    return hashlib.sha256(raw).hexdigest()


def _load_policy(raw):
    _need(type(raw) is bytes and len(raw) <= 16 * 2**20,
          'bounded immutable fixed policy bytes')
    _need(_sha(raw) == POLICY_SHA256, 'exact external fixed policy digest')
    # Only the exact authenticated byte sequence is parsed; no caller policy.
    return json.loads(raw)


def _physical_census(policy, physical_pins, physical_sizes):
    _need(type(physical_pins) is dict and type(physical_sizes) is dict and
          0 < len(physical_pins) <= MAX_FILES and
          physical_pins.keys() == physical_sizes.keys(),
          'one complete physical pin and size map')
    total = 0
    encoded_bound = 0
    for path, digest in physical_pins.items():
        _need(type(path) is str and 1 < len(path) <= 4096 and
              path.startswith('/') and '\x00' not in path and '\\' not in path and
              str(PurePosixPath(path)) == path and '..' not in PurePosixPath(path).parts,
              'canonical physical path')
        _need(type(digest) is str and re.fullmatch('[0-9a-f]{64}', digest) is not None,
              'physical SHA256')
        encoded_bound += 6 * len(path) + len(digest) + 8
        _need(encoded_bound <= 32 * 2**20, 'bounded physical map encoding')
        size = physical_sizes[path]
        _need(type(size) is int and 0 <= size <= MAX_LEAF_BYTES,
              'authenticated finite physical leaf size')
        total += size
    _need(all(physical_pins.get(p) == h for p, h in
              policy['required_physical_base'].items()), 'complete fixed physical base')
    _need(not (set(physical_pins) & set(policy['whole_representations'])),
          'logical whole cannot be a physical pin')
    _check_census(policy, len(physical_pins), total)
    return len(physical_pins), total


def _check_census(policy, physical_file_count, physical_bytes):
    _need(type(physical_file_count) is int and
          len(policy['required_physical_base']) <= physical_file_count <= MAX_FILES,
          'authenticated finite physical file count')
    _need(type(physical_bytes) is int and 0 <= physical_bytes <= TOTAL_BYTES,
          'authenticated physical byte total')
    _need(physical_bytes + INDEX_BYTES + WORK_BYTES + FIXED_POST_DERIVED_BYTES
          <= TOTAL_BYTES, 'fixed nominal raw+index+work+replay bound')


def _coverage(policy_sha256, tag, spec, represented, whole=False):
    return {
        'schema': ('promotion_v13_historical_whole_map_coverage_v1' if whole else
                   'promotion_v13_historical_map_coverage_v1'),
        'policy_sha256': policy_sha256,
        'operation_tag': tag,
        'source_record': dict(spec['source_record']),
        'logical_map_sha256': spec['logical_map_canonical_sha256'],
        'represented_pairs_sha256': _sha(_canon(represented)),
        'represented_count': len(represented),
        'complete_represented_coverage': True,
        'proof_acceptance': False,
        'full_port_complete': False,
    }


def _expected_witness(policy, policy_sha256, phase_mode):
    _need(type(phase_mode) is str and phase_mode in PHASE_MODES,
          'closed reviewed phase schedule')
    selected = policy['G7']['selected_logical_obligations']
    phases = {}
    for phase in sorted(PHASE_MODES[phase_mode]):
        maps = {}
        for tag, spec in sorted(policy['G7']['map_contexts'].items()):
            represented = {p: selected[p]['sha256'] for p in spec['selected_paths']}
            maps[tag] = _coverage(policy_sha256, tag, spec, represented)
        wholes = {}
        for tag, spec in sorted(policy['whole_map_contexts'].items()):
            if phase in spec['required_phases']:
                wholes[tag] = _coverage(policy_sha256, tag, spec,
                                        spec['represented_refs'], whole=True)
        phases[phase] = {
            'maps': maps, 'whole_maps': wholes,
            'whole_refs': {p: spec['whole']['sha256'] for p, spec in
                           sorted(policy['whole_representations'].items())},
            'post_result_sha256': policy['fixed_post_replay']['expected_result_canonical_sha256'],
            'completed': True,
        }
    return {
        'schema': 'promotion_v13_historical_representation_summary_v1',
        'policy_sha256': policy_sha256, 'g7_archive_verified': True,
        'phases': phases, 'current_filesystem_identity': False,
        'usable_as_origin': False, 'proof_acceptance': False,
        'full_port_complete': False,
    }


def _expected_accounting(phase_mode, count, total):
    phases = sorted(PHASE_MODES[phase_mode])
    # Exactly one fixed_post_replay export and one finish_phase->summary export
    # per phase; only summary calls accounting. No extra observations allowed.
    return {
        'schema': 'promotion_v13_shared_operation_budget_accounting_v1',
        'physical_file_count': count, 'physical_bytes': total,
        'index_reserved_bytes': INDEX_BYTES,
        'operation_work_reserved_bytes': 0, 'derived_whole_reserved_bytes': 0,
        'charged_bytes': total + INDEX_BYTES,
        'retained_metadata_export_count': 2 * len(phases),
        'retained_accounting_export_count': len(phases),
        'poisoned': False, 'active_operation': None, 'active_scope': None,
        'active_phase': None, 'completed_phases': phases,
        'current_filesystem_identity_claimed': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }


def _validate(summary, policy, policy_sha256, phase_mode, count, total):
    _check_census(policy, count, total)
    expected = _expected_witness(policy, policy_sha256, phase_mode)
    expected['accounting'] = _expected_accounting(phase_mode, count, total)
    _need(_same(summary, expected), 'exact completed historical representation contract')
    return True


def validate_summary(summary, *, policy_raw, phase_mode, physical_pins, physical_sizes):
    """Check the exact contract using independently authenticated per-path sizes.

    Bytes are not read or hashed here. Post metadata callers may derive both maps
    from their already authenticated complete inventory; buffer owners use len().
    Map completeness/authenticity is an external caller obligation.
    """
    policy = _load_policy(policy_raw)
    count, total = _physical_census(policy, physical_pins, physical_sizes)
    return _validate(summary, policy, POLICY_SHA256, phase_mode, count, total)


def _compare(original, expanded, policy, policy_sha256,
             original_physical_pins, original_physical_sizes,
             expanded_physical_pins, expanded_physical_sizes):
    old_count, old_total = _physical_census(policy, original_physical_pins,
                                           original_physical_sizes)
    new_count, new_total = _physical_census(policy, expanded_physical_pins,
                                           expanded_physical_sizes)
    _need(all(expanded_physical_pins.get(p) == h and
              expanded_physical_sizes.get(p) == original_physical_sizes[p]
              for p, h in original_physical_pins.items()),
          'expanded map preserves every original physical pin and size')
    _validate(original, policy, policy_sha256, 'prepare-only', old_count, old_total)
    _validate(expanded, policy, policy_sha256, 'prepare-only', new_count, new_total)
    old_witness = {k: v for k, v in original.items() if k != 'accounting'}
    new_witness = {k: v for k, v in expanded.items() if k != 'accounting'}
    _need(_same(old_witness, new_witness), 'identical validated logical witnesses')
    return True


def compare_preparation_summaries(original, expanded, *, policy_raw,
                                  original_physical_pins, original_physical_sizes,
                                  expanded_physical_pins, expanded_physical_sizes):
    """Validate BOTH prepare-only summaries/censuses, then exact witness equality.

    Physical expansion may change the census and therefore accounting; no other
    summary field is ignored. No origin or payload-verification credit is issued.
    """
    policy = _load_policy(policy_raw)
    return _compare(original, expanded, policy, POLICY_SHA256,
                    original_physical_pins, original_physical_sizes,
                    expanded_physical_pins, expanded_physical_sizes)
