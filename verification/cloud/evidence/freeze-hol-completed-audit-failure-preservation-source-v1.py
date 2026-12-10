"""Freeze a finite source-only packet; never dereference historical artifact labels."""
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence'
OUT = E / 'hol-completed-audit-failure-preservation-source-v1'
OBS = E / 'hol-completed-audit-failed-observation-v1'
CANDIDATE = C / 'hol-completed-audit-failure-preservation-source-v1.json'
WORKER = E / 'preserve-hol-completed-audit-failure-v1.py'
ALLOW = {
    WORKER, E / 'preserve-persistent-string-promotion-generation3-failure-v1.py',
    E / 'prepare-hol-completed-audit-failure-preservation-source-v1.py',
    E / 'test-hol-completed-audit-failure-preservation-v1.py', Path(__file__),
    E / 'observe-hol-completed-audit-failure-v1.py', C / 'linux_job.py',
    C / 'HOL_COMPLETED_AUDIT_FAILURE_PRESERVATION_SOURCE_V1.md',
    *(OBS / n for n in ('observation.json', 'inventory.json', 'tool-collection.json')),
    *(OUT / n for n in ('exact-source-dispatch-guard.py.txt', 'extra-controls.json',
        'launch-recipe.json', 'preparation-inputs.json', 'synthetic-test-results-v1.json',
        'exact-preparation-tool-collection.json', 'exact-pure-test-launch.json',
        'exact-pure-test-terminal.json')),
}
OUTPUTS = {CANDIDATE, OUT / 'manifest.json', OUT / 'freeze.json'}

def audit(event, args):
    if event == 'open':
        raw, mode, flags = args
        if not isinstance(raw, (str, bytes)) or Path(raw) not in ALLOW | OUTPUTS:
            raise RuntimeError('source-only finite open refusal: ' + str(raw))
        writing = isinstance(mode, str) and any(x in mode for x in 'wax+')
        if writing and Path(raw) not in OUTPUTS:
            raise RuntimeError('immutable source write refusal')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn', 'os.exec'):
        raise RuntimeError('source-only process/network refusal')

sys.addaudithook(audit)

def descriptor(path, expected=None):
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected
    return {'path': str(path.relative_to(ROOT)), 'sha256': sha, 'bytes': len(raw)}

def load(path):
    return json.loads(path.read_bytes())

def save(path, value):
    with path.open('x') as f:
        json.dump(value, f, sort_keys=True, indent=2, allow_nan=False)
        f.write('\n')
    return descriptor(path)

worker = descriptor(WORKER, 'd5805c077661073e08779e726f5afc00bff6d9a0c89aecf660be81278397096f')
controls = descriptor(OUT / 'extra-controls.json', 'e08d918d0ceff984c610eb0e21092c33edc12011b33d2b9e42ee62fc29e4c850')
recipe_ref = descriptor(OUT / 'launch-recipe.json', '788d47c9663fd9296daaa75315375033a2fd76e71cc3a46f41a91e3e10972281')
observation = descriptor(OBS / 'observation.json', '4add016bf03cfc8b30bd0864ff3e45763800eddb1863fa50d27b18361a3aa921')
inventory_ref = descriptor(OBS / 'inventory.json', '79c63de0d86292bfcf0ac541b624179adf578ca742734ca98e23cf8fdf13760d')
inventory = load(OBS / 'inventory.json')
plan = load(OUT / 'extra-controls.json')
recipe = load(OUT / 'launch-recipe.json')
tests = load(OUT / 'synthetic-test-results-v1.json')
terminal = load(OUT / 'exact-pure-test-terminal.json')
assert terminal['tool_result']['exit_code'] == 0
assert len(tests['cases']) == 106 and all(c['passed'] is True for c in tests['cases'])
assert len(recipe['exact_input_sha256']) == 824 and len(plan['extra_controls']) == 9
assert len(inventory) == 819
# Inventory values below are immutable supplied labels, never paths passed to open.
original_paths = {r['path'] for r in inventory.values()}
new_paths = set(plan['extra_controls']) | {str(OUT / 'extra-controls.json')}
assert not original_paths.intersection(new_paths)
assert len(original_paths | new_paths) == 829
candidate = save(CANDIDATE, {
    'schema': 'hol_completed_audit_failure_preservation_source_candidate_v1',
    'status': 'source_only_candidate_pending_independent_and_root_review',
    'scope': 'Whole failed completed-audit session 82422 generation preservation; no proof or origin acceptance.',
    'worker': worker, 'extra_controls': controls, 'inert_launch_recipe': recipe_ref,
    'root_retained_observation': observation, 'root_retained_inventory': inventory_ref,
    'baseline_preserver': descriptor(E / 'preserve-persistent-string-promotion-generation3-failure-v1.py',
        '9e19cd84afd8f23ba7663f218b66716dff8a80c38761192d1a44e49b0c056975'),
    'historical_census': {'session_id': 82422, 'root_count': 4, 'member_count': 819,
        'file_count': 814, 'directory_count': 5, 'file_bytes': 584261704,
        'declared_inputs': 794, 'retained_controls': 795, 'auditor_reached': False,
        'failure': "ValueError: Invalid isoformat string: '2026-12-10 13:53:49 UTC'",
        'accepted_HOL_replay_units_unchanged': 242, 'old42729_terminal_remains_lost': True},
    'finite_archive_plan': {'old819_inventory_immutable': True, 'new_explicit_source_controls': 9,
        'controls_plan_self_included_without_self_hash': True, 'planned_archive_members': 829,
        'planned_runner_input_files': 824, 'no_selection_auto_expansion': True},
    'source_contract': [
        'Strict duplicate-free JSON, exact integer/Boolean types and hash-pinned finite observation/inventory.',
        'Canonical absolute non-.env paths, real directory ancestors, single-link regular files, opened-descriptor and path identity.',
        'Exact four-root immediate directory membership; unlisted children refused before file reads.',
        'Exact 794 declared-input set and retained 795 controls; failed terminal, complete runner transcript and guard failure bound.',
        'Exclusive fresh output directory; no original input modification, extraction, resume or acceptance.',
        'Entire gzip envelope EOF/CRC/single-member validation plus full tar name/kind/size/metadata/payload/membership validation.',
        'PAX mtime nanoseconds and terminal zero padding checked; no concatenated gzip members or trailing bytes.',
        'Original and extra-control inventory equality before, after and after archive hash/readback.',
        'Both linux_job and worker execute the hash-checked source buffer under isolated, unoptimized Python with active override rejection.',
        'The exact linux_job recipe uses 2 GiB RSS cap, 180-second timeout, 7 GiB reserve and the shared proof lock.'
    ],
    'source_changes_from_prior_generation': [
        'Replace prior generation discovery with exact immutable supplied 819-member inventory and explicit source controls.',
        'Reject exact .env filenames as well as suffixes and parent components; strengthen canonical and descriptor identity checks.',
        'Close metadata, input, failure and terminal contracts with strict types; preserve all failure bytes without accepting them.',
        'Retain complete_gzip function AST exactly; adapt complete tar/metadata/padding verification and preserve before/after inventories.'
    ],
    'synthetic_validation': {'results': descriptor(OUT / 'synthetic-test-results-v1.json'),
        'cases': 106, 'positive': 14, 'refusal': 92, 'all_passed': True,
        'scope': 'Pure retained-metadata and in-memory synthetic archive/descriptor fixtures only; no actual original files, process, environment, lock or archives accessed.'},
    'required_later_root_actions': [
        'Independent source review and root disposition of exact frozen worker, plan, guard, runner and recipe.',
        'Fresh root check of all 231 predecessor groups plus later jobs and all known control PIDs.',
        'Fresh canonical interpreter identity, cleared active overrides, at least 9 GiB headroom and 2 GiB free disk.',
        'Fresh exclusive destination and job evidence roots; root-controlled serial activation under shared lock.',
        'Collect the original preservation runner terminal and fully review actual archive and unchanged-inventory evidence.',
        'Retain oversized resulting whole archives externally unless a separately reviewed portable part scheme is provided.'
    ],
    'historical_absence_is_current_admission': False,
    'actual_activation': None, 'actual_fresh_absence': None, 'actual_resources': None,
    'actual_runner_terminal': None, 'actual_archive': None,
    'original_inventory_paths_dereferenced_in_source_task': False,
    'actual_preservation_job_started': False, 'execution_authorization': False,
    'whole_generation_preservation_complete': False, 'usable_as_origin': False,
    'proof_acceptance': False, 'full_port_complete': False,
})
files = {str(p.relative_to(ROOT)): descriptor(p) for p in sorted(ALLOW | {CANDIDATE})}
manifest = save(OUT / 'manifest.json', {
    'schema': 'hol_completed_audit_failure_preservation_source_manifest_v1',
    'files': files, 'member_count': len(files),
    'original_descriptor_paths_followed': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
freeze = save(OUT / 'freeze.json', {
    'schema': 'hol_completed_audit_failure_preservation_source_freeze_v1',
    'candidate': candidate, 'manifest': manifest, 'worker': worker,
    'extra_controls': controls, 'inert_launch_recipe': recipe_ref,
    'source_only': True, 'actual_job_started': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'candidate': candidate['sha256'], 'manifest': manifest['sha256'],
    'freeze': freeze['sha256'], 'source_members': len(files), 'pure_cases': 106,
    'actual_job_started': False, 'full_port_complete': False}))
