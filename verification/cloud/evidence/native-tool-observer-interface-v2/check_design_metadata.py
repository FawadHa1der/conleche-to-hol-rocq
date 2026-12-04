"""Pure repository metadata/projection checks, not an observer or auditor.

No Lean source is executed, no runtime environment is read, and no embedded
installation/build path is followed. Synthetic maps establish only finite
closed-schema coverage and distinguishability, not runtime correctness.
"""
from pathlib import Path, PurePosixPath
import copy
import gzip
import hashlib
import json
import re
import stat

ROOT = Path(__file__).absolute().parents[4]
C = ROOT / 'verification/cloud'
OUT = Path(__file__).absolute().parent
inputs = {}
buffers = {}


def record(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}


def read(path):
    p = Path(path)
    if not p.is_absolute(): p = ROOT / p
    assert p.is_relative_to(ROOT) and '..' not in p.parts, p
    assert p.suffix in ('.py','.json','.md','.lean','.gz','.log'), p
    for q in (p,*p.parents):
        assert not stat.S_ISLNK(q.lstat().st_mode), q
    assert stat.S_ISREG(p.lstat().st_mode), p
    data = p.read_bytes()
    key = str(p.relative_to(ROOT))
    assert key not in inputs or inputs[key] == record(data), ('changed input',key)
    inputs[key] = record(data); buffers[key] = data
    return data


def parsed(path): return json.loads(read(path))


v1 = C / 'native-tool-observer-interface-design-v1.json'
v2 = C / 'native-tool-observer-interface-design-v2.json'
root_disposition = C / 'native-tool-observer-root-design-disposition-v1.json'
expected = {
    str(v1):'e596b94cfec869687d3f44a6cdce047beff47dff79ce9543c6c28ed46b87f77d',
    str(root_disposition):'53a041358a286c0071202819e1ece1973a9ba73706fbfe94378b17839a2e3c22',
    str(C / 'native-tool-observer-independent-design-review-v1.json'):'c8054091915636c04c40649bb245a969fe48892972e558bf943e2d96734f8e2a',
    str(C / 'evidence/native-tool-observer-interface-v1/manifest.json'):'24d68326794955187d947ebec345ae9e4b91e1dff964bbdb1b3f123ba2288fd6',
}
for path, digest in expected.items(): assert record(read(path))['sha256'] == digest
root = parsed(root_disposition)
for path, digest in root['checked_files'].items():
    assert record(read(path))['sha256'] == digest, path
old, design = parsed(v1), parsed(v2)
assert record(read(design['document']['path'])) == {k:design['document'][k] for k in ('bytes','sha256')}
for path, wanted in design['repository_pins'].items():
    assert wanted['path'] == path
    assert record(read(path)) == {k:wanted[k] for k in ('bytes','sha256')}
packet = C / 'evidence/native-tool-observer-interface-v1'
manifest = parsed(packet / 'manifest.json')
for name, wanted in manifest['files'].items():
    assert not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts
    assert record(read(packet / name)) == wanted, name
review_manifest = parsed(C / 'evidence/native-tool-observer-independent-design-review-v1/manifest.json')
for path, wanted in review_manifest['files'].items():
    assert record(read(path)) == {k:wanted[k] for k in ('bytes','sha256')}
acquisition = parsed(packet / 'source-acquisition.json')
inventories = {}
for name, wanted in acquisition['inventory_metadata'].items():
    data = read(name); assert record(data) == wanted
    inventories[Path(name).name.split('-inventory')[0]] = json.loads(gzip.decompress(data))
source_counts = {'conagua':0,'conleche':0}
snapshots = {}
for external_label_never_followed, row in acquisition['sources'].items():
    assert record(read(row['snapshot'])) == {k:row[k] for k in ('bytes','sha256')}
    saved = inventories[row['project']][row['inventory_key']]
    assert saved['sha256'] == row['sha256'] and saved['size'] == row['bytes']
    source_counts[row['project']] += 1; snapshots[row['snapshot']] = row
assert source_counts == {'conagua':27,'conleche':27}
for anchor in design['source_definition_anchors']:
    row = snapshots[anchor['snapshot']]
    assert row['project'] == anchor['project'] and row['source_commit'] == anchor['commit']
    assert row['sha256'] == anchor['sha256']
    line = read(anchor['snapshot']).decode().splitlines()[anchor['line'] - 1]
    assert anchor['definition'] in line, anchor
assert design['source_definition_anchors'][:96] == old['source_definition_anchors']
assert len(design['source_definition_anchors']) == 118

added = ['LAKE_CACHE_KEY','LAKE_CACHE_ARTIFACT_ENDPOINT',
         'LAKE_CACHE_REVISION_ENDPOINT','LAKE_CACHE_SERVICE']
schema = design['raw_schema']; types = schema['types']
observed = types['Environment']['exact_names_order']
assigned = types['EnvProjection']['assignments']['exact_selected_linux_name_order']
old_observed = old['raw_schema']['types']['Environment']['exact_names_order']
expected_observed = list(old_observed)
position = expected_observed.index('LAKE_NO_CACHE') + 1
expected_observed[position:position] = added
assert observed == expected_observed
assert len(observed) == len(set(observed)) == 40
assert len(assigned) == len(set(assigned)) == 24
assert not set(assigned) - set(observed)
assert set(assigned) - set(old_observed) == set(added)
assert schema['lake_child_additional_fields'] == {}
expected_raw_schema = copy.deepcopy(old['raw_schema'])
expected_raw_schema['common_fields']['schema'] = 'literal:selected_tool_observation_raw_v2'
expected_raw_schema['types']['Environment']['exact_names_order'] = expected_observed
assert schema == expected_raw_schema
coverage = design['assignment_name_coverage_contract']
assert coverage['assignment_names_exact_order'] == assigned
assert coverage['common_names_exact_order'] == observed
assert design['correction']['v1_raw_report_accepted'] is False

source_orders = {}
constraints = design['selected_cache_forwarding_constraints']
for project in source_counts:
    base = packet / 'sources' / project
    env = read(base / 'lake/Lake/Config/Env.lean').decode()
    section = env[env.index('public def baseVars'):env.index('/--\nThe default search path')]
    names = re.findall(r'\("([A-Z_]+)",', section)
    native = read(base / 'lake/Lake/Util/NativeLib.lean').decode()
    assert 'else if Platform.isOSX then\n    "DYLD_LIBRARY_PATH"\n  else\n    "LD_LIBRARY_PATH"' in native
    source_orders[project] = names + ['LD_LIBRARY_PATH']
    assert source_orders[project] == assigned
    for name in added:
        row = constraints['source_expressions'][name]
        assert row['compute_field'] + ' := ' + row['compute_expression'] in env
        assert '("' + name + '", ' + row['baseVars_expression'] + '),' in section
    assert 'if url.back == \'/\' then url.dropEnd 1 |>.copy else url' in env
    io = read(base / 'Init/System/IO.lean').decode()
    assert 'A `none`, causes the entry to be removed from the environment,' in io
    assert 'Variables are processed from left to right.' in io
    cli = read(base / 'lake/Lake/CLI/Main.lean').decode()
    assert re.search(r'else\s+pure config\.lakeEnv\.vars', cli)
for name in added:
    row = constraints['expected_values'][name]
    assert all(row[key] is None for key in ('expected_A_environment_value',
        'expected_A_Env_vars_assignment_value','expected_B_environment_value'))
    assert row['pair_key_required_even_when_null'] is True
    assert row['any_observed_string_rejected'] is True
    assert row['missing_is_not_absent'] is True

# Fictional maps only. These are finite projection facts, not environment
# construction, Lean evaluation, raw-record parsing or actual audit execution.
baseline = {name:'SYNTHETIC-BASE' for name in observed}
baseline.update({name:None for name in added})
synthetic = []
for name in assigned:
    changed = dict(baseline, **{name:'SYNTHETIC-CHANGED'})
    a = [[k,baseline[k]] for k in observed]
    b = [[k,changed[k]] for k in observed]
    assert a != b
    synthetic.append({'name':name,'V2_projection_distinguishes_set_change':True})
closed_v1_examples = []
for name in added:
    for value in ('',' ','null','SYNTHETIC-SET'):
        changed = dict(baseline, **{name:value})
        assert [[k,baseline[k]] for k in old_observed] == [[k,changed[k]] for k in old_observed]
        assert [[k,baseline[k]] for k in observed] != [[k,changed[k]] for k in observed]
        assert value is not constraints['expected_values'][name]['expected_B_environment_value']
        closed_v1_examples.append({'name':name,'synthetic_value':value,
            'V1_projection_ambiguous':True,'V2_projection_distinct':True,
            'matches_selected_expected_null':False})
shape_cases = []
for label, names in [('omission',observed[:position] + observed[position+1:]),
                     ('duplicate',observed + [added[0]]),
                     ('reordered',list(reversed(observed))),
                     ('extra',observed + ['SYNTHETIC_EXTRA'])]:
    assert names != observed
    shape_cases.append({'case':label,'equals_normative_name_vector':False})

changed_keys = {'schema','document','repository_pins','source_definition_anchors',
                'raw_schema','critical_gates','prerequisite_risk_note','open_items'}
for key in old:
    if key not in changed_keys: assert design[key] == old[key], key
assert design['critical_gates'][0] == old['critical_gates'][0]
assert all(value is None for value in design['actual_bindings'].values())
assert constraints['actual_constructed_outer_map'] is None and constraints['actual_observations'] is None
for key in ('binary_reads_or_probes','compiler_isa_correspondence','execution_authorized',
            'full_port_complete','implementation_started','native_or_proof_commands_run',
            'prefix_wide_scan','resource_approved','runtime_acceptance'):
    assert design[key] is False, key
before = dict(inputs)
for path in before: read(path)
assert before == inputs
result = {
    'schema':'native_tool_observer_interface_v2_pure_metadata_checks',
    'scope':'Repository source/metadata and fictional projection checks only; no observer/auditor implementation.',
    'V1_root_checked_files_rehashed':len(root['checked_files']),
    'V1_manifest_files_rehashed':len(manifest['files']),
    'V2_repository_pins_rehashed':len(design['repository_pins']),
    'retained_source_snapshots':source_counts,'definition_field_contract_anchors':118,
    'saved_distribution_inventories_checked':2,
    'common_observed_name_count':40,'assignment_name_count':24,
    'complete_assignment_name_coverage':True,'missing_assignment_names':[],
    'source_assignment_orders':source_orders,
    'synthetic_assignment_projection_checks':synthetic,
    'V1_ambiguity_examples_closed':closed_v1_examples,
    'normative_name_vector_shape_checks':shape_cases,
    'V1_raw_schema_compatible_with_V2':False,
    'all_prior_unmodified_fields_preserved':True,
    'D_both_successful_actual_defaults_met':False,
    'separate_explicit_target_investigation_waives_D':False,
    'inputs':inputs,'input_hashes_unchanged_after_check':True,
    'independent_review':None,'root_design_clearance':None,
    'actual_observation':False,'implementation_started':False,
    'native_or_proof_commands_run':False,'binary_or_prefix_or_process_reads':False,
    'lock_acquisition':False,'execution_authorized':False,'resource_approved':False,
    'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False,
}
with (OUT / 'metadata-checks.json').open('x') as stream:
    json.dump(result,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({key:result[key] for key in ('V1_root_checked_files_rehashed',
    'V1_manifest_files_rehashed','V2_repository_pins_rehashed','definition_field_contract_anchors',
    'common_observed_name_count','assignment_name_count','complete_assignment_name_coverage')},sort_keys=True))
