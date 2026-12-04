#!/usr/bin/env python3
"""Source-only continuation design; never read native builds or execute tools."""
import hashlib
import json
from pathlib import Path
import re
import sys

REPO = Path(__file__).resolve().parents[4]
CLOUD = REPO / 'verification/cloud'
LOGS = REPO / 'verification/logs'


def deny_native(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        name = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if str(Path(name).absolute()).startswith('/workspace/.proof-native/'):
            raise AssertionError('native build/evidence reads forbidden')
    if event in ('subprocess.Popen', 'os.system', 'fcntl.flock'):
        raise AssertionError('process and proof-lock operations forbidden')


sys.addaudithook(deny_native)
sys.path.insert(0, str(CLOUD))
import hol_export_ownership_v1 as ownership
pins = {}
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
encoded_sha = lambda value: hashlib.sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def pin(path, expected=None):
    digest = sha(path)
    if expected is not None and digest != expected:
        raise ValueError('changed source metadata: ' + str(path))
    pins[str(path.relative_to(REPO))] = digest
    return digest


def load(path, expected=None):
    pin(path, expected)
    return json.loads(path.read_text())


old = load(CLOUD / 'hol-after-206-continuation-map-v1.json', 'a2d960ff0dbf84cea199330dc636a5ef78816c59a7b7d2d012694c619ad93184')
pin(CLOUD / 'hol-after-242-reconstruction-design-v1.json', '5d098191084f955b98312e87890f17ed04d86d953367c6e88c24a8df5baf69f1')
pin(Path(ownership.__file__))
export_catalog = load(CLOUD / 'hol-baseline-export-catalog-v1.json', 'fdc91609270f12e7370eafb7f984f5fc91951fbddeb1922ccfbf911fc8e92938')
export_catalog_rows = {r['cohort']: r for r in export_catalog['cohorts']}
auditor_pins = {
    'static_next32': '726bdccace0d2eb28c84cc34079b4685e0688f7e39baaccffa3776539685b32d',
    'static_third32': 'ab1c31275a32ecd902436bb48a05f290099172393fd0c4b041d6475917214ee8',
    'static_fourth32': 'c574cc3c592f46bac4af80507337d6ec05d57b18f2af010c2dc908d9156ba171',
    'promise_protocol': '71e98a055dce40de44b7c72a5f9f7bb55aeb04541929212b48589a7be11aaeca',
    'promise_force': 'd740760a3a2bcbcb912a3d442512006b98c1e6c27daaab0d1daf67a7481e71f2',
    'promise_force_cache': 'f9f53afd0afece34d493305052153325e6e2098d154f252e5adec6792615c67f',
    'dynamic_restore_stage1': 'f4523df624671e97dfb6b74dd12c4cdaca91118a8bffc2c4b29957aa9e4eca1a'}
project = load(CLOUD / 'hol-project-reconstruction-manifest-v1.json', 'c56e1db0932ab95f0dc6f937d3f2a1284c9c5a53c7b3b6164b60c16917028ff0')
catalog = load(LOGS / 'hol-native-base774-feasibility-v1.json', 'dcc72fa0eab8fa7729fec89445d05416e90ccf4268fe0b417e062e205e1f243c')
support = load(CLOUD / 'hol-compile-support-manifest-v2.json', '20542c3442f177dffd50d6d26b440af671664c600f824abe1e67cdb15ee79ff1')
closure = load(LOGS / 'hol-native-semantic-closure-v2.json', '5ddc4c2816efd2f048fa6819b6d4073e1b5595c49549d4cc7aec8ac78be045f9')
stage2 = load(LOGS / 'hol-native-dynamic-restore-stage2-proof-proposal-v4.json', '4083a1029d9499e4e46bda5f5ed447a6971f05cd78b0f54ed89c8da4dc736080')
stage2_build = load(LOGS / 'hol-native-dynamic-restore-stage2-build-proposal-v8.json', 'd1fb1967e6d19749c74738793dea77b1c4ad35df0c1e6a64f0ec23ac04086497')
pin(CLOUD / 'rebuild_hol_static32.py', '14a6cdb9e1c90d07eb51cb0bcb5389f8152d3ac2b803772d0cf155b8ae290445')
pin(CLOUD / 'static32-linux-plan-v1.json', '1652bf0ad4339cef0a97b359fa3cd08ecd61eaeaee4ea802d71c995fa7c67e3f')
pin(CLOUD / 'review_hol_static32_v3.py', '8633f0f5f81c4aa229cc16d5a0177e35a7233c69a89a2a272f2058009697cc8f')
source_rows = {r['unit']: r for r in project['sources']}
support_rows = {r['unit']: r for r in support['compile_support_sources']}
prefix = list(catalog['load_order'][:118])
for name in ('relational11', 'table21', 'checked-parts56'):
    selection = load(LOGS / ('hol-native-' + name + '-selection-v1.json'))
    prefix += selection['topological_order']
assert len(prefix) == len(set(prefix)) == 206
for cohort in old['cohorts'][:2]:
    prefix += [r['unit'] for r in cohort['sources_in_replay_order']]
assert len(prefix) == len(set(prefix)) == 242
available = set(prefix) | set(project['toolchain_and_core_units'])
cohorts = []
count = 242
for old_row in old['cohorts'][2:]:
    name = old_row['cohort']
    ledger_path = REPO / old_row['expected_export_ledger']
    ledger = load(ledger_path, old_row['expected_export_ledger_sha256'])
    catalog_exports = export_catalog_rows[name]
    assert catalog_exports['source_ledger_sha256'] == old_row['expected_export_ledger_sha256']
    assert catalog_exports['ordered_exports'] == [
        {'name': r['name'], 'conclusion_sha256': hashlib.sha256(bytes.fromhex(r['conclusion_hex'])).hexdigest(),
         'encoding_bytes': len(bytes.fromhex(r['conclusion_hex']))} for r in ledger]
    auditor_path = LOGS / ('hol-native-' + name.replace('_', '-') + '-export-audit-v1.ml')
    pin(auditor_path, auditor_pins[name])
    source_texts = {}
    for old_source in old_row['sources_in_replay_order']:
        record = source_rows[old_source['unit']]
        source_path = REPO / record['source']
        pin(source_path, record['sha256'])
        source_texts[old_source['unit']] = source_path.read_text()
    export_variable = 'actual_exports' if name == 'dynamic_restore_stage1' else 'native_' + name + '_exports'
    assigned_exports = ownership.assign_exports(auditor_path.read_text(), export_variable, source_texts, ledger)
    selection = None
    if old_row['selection_sha256']:
        selection = load(LOGS / ('hol-native-' + name.replace('_', '-') + '-selection-v1.json'), old_row['selection_sha256'])
    selected = {r['unit']: r for r in selection['records']} if selection else {}
    rows = []
    for old_source in old_row['sources_in_replay_order']:
        unit = old_source['unit']
        record = source_rows[unit]
        source = REPO / record['source']
        pin(source, record['sha256'])
        assert record['sha256'] == old_source['source_sha256']
        declared = selected.get(unit, {})
        descriptor = declared.get('descriptor', record['historical_runtime_descriptor'])
        opens = re.findall(r'^open\s+([A-Z][A-Za-z0-9_]*)\s*;;', source.read_text(), re.M)
        dependencies = sorted(set(descriptor['required_initializers'] + descriptor.get('relocation_get_compunits', []) + opens))
        missing = [u for u in dependencies if u not in available and not u.startswith('Stdlib')]
        if missing:
            raise ValueError('recorded dependency outside prospective closure: ' + unit + str(missing))
        row = {'unit': unit, 'source': record['source'], 'source_sha256': record['sha256'],
               'compiled_filename': record['compiled_unit_filename'],
               'recorded_runtime_dependencies': descriptor['required_initializers'],
               'recorded_relocation_globals': descriptor.get('relocation_get_compunits', []),
               'literal_source_open_dependencies': opens,
               'all_recorded_dependencies_available_in_order': True,
               'exact_export_names': [r['name'] for r in assigned_exports if r['source_unit'] == unit],
               'exact_export_bindings': [r for r in assigned_exports if r['source_unit'] == unit],
               'historical_interface_sha256': declared.get('interface_sha256'),
               'fresh_interface_sha256': None, 'fresh_compile_acceptance': False}
        if unit in support_rows:
            scope = support_rows[unit]['command_line_open_scope']
            group = support['namespace_scopes'][scope['group']]
            original = group['base_opens'] + group['append_order'][:scope['prior_units_count']]
            assert encoded_sha(original) == support_rows[unit]['ordered_opens_json_sha256']
            reconstructed = [u for u in original if u in available]
            row.update(original_full_ordered_opens_sha256=encoded_sha(original),
                       original_full_ordered_open_count=len(original),
                       proposed_reconstructed_ordered_opens=reconstructed,
                       omitted_original_interface_support_units=[u for u in original if u not in available],
                       historical_argv_identity_claimed=False)
        else:
            row['namespace_recipe_status'] = 'exact separate-source compiler scope still needs dedicated review'
        rows.append(row)
        available.add(unit)
    after = count + len(rows)
    ownership.verify_partition(rows, ledger, assigned_exports)
    cohorts.append({'cohort': name, 'source_count': len(rows), 'expected_export_count': len(ledger),
                    'prefix_before_if_predecessors_pass': count, 'prefix_after_if_passes': after,
                    'source_order': [r['unit'] for r in rows], 'sources': rows,
                    'exact_export_ledger': old_row['expected_export_ledger'],
                    'exact_export_ledger_sha256': old_row['expected_export_ledger_sha256'],
                    'export_ownership_producer': str(auditor_path.relative_to(REPO)),
                    'export_ownership_producer_sha256': auditor_pins[name],
                    'export_ownership_variable': export_variable,
                    'printed_name_formats': sorted({r['name_format'] for r in assigned_exports}),
                    'all_ledger_exports_assigned_exactly_once': True,
                    'export_name_conclusion_sha256': [{'name': r['name'], 'conclusion_sha256': hashlib.sha256(bytes.fromhex(r['conclusion_hex'])).hexdigest()} for r in ledger],
                    'actual_result_sha256': None, 'actual_ledger_sha256': None,
                    'runtime_definition_count': None, 'runtime_timeout_seconds': None,
                    'ready': False, 'authorized': False, 'accepted': False})
    count = after
assert count == 342
assert set(prefix) | {r['unit'] for c in cohorts for r in c['sources']} == {
    r['unit'] for r in project['sources'] if r['phase'] == 'historical_baseline'}
assert sum(c['source_count'] for c in cohorts) == 100
assert sum(c['expected_export_count'] for c in cohorts) == 516
stage2_source_set = {r['unit'] for r in project['sources'] if r['phase'] == 'stage2_pending'}
stage2_order = [u for u in stage2['load_units'] if u in stage2_source_set]
assert len(stage2_order) == len(stage2_source_set) == 31
build_rows = {r['unit']: r for r in stage2_build['new_sources']}
stage2_rows = []
for unit in stage2_order:
    record = source_rows[unit]
    source = REPO / record['source']
    pin(source, record['sha256'])
    assert build_rows[unit]['source_sha256'] == record['sha256']
    descriptor = record['historical_runtime_descriptor']
    opens = re.findall(r'^open\s+([A-Z][A-Za-z0-9_]*)\s*;;', source.read_text(), re.M)
    deps = set(descriptor['required_initializers'] + descriptor.get('relocation_get_compunits', []) + opens)
    assert all(u in available or u.startswith('Stdlib') for u in deps), unit
    command = build_rows[unit]['command']
    stage2_rows.append({'unit': unit, 'source': record['source'], 'source_sha256': record['sha256'],
                        'recorded_runtime_dependencies': descriptor['required_initializers'],
                        'literal_source_open_dependencies': opens,
                        'historical_compiler_opens': [command[i+1] for i, v in enumerate(command) if v == '-open'],
                        'historical_original_declared_cmi_required': unit in stage2_build['declared_interfaces'],
                        'fresh_linux_interface_sha256': None,
                        'exact_export_names': [n for n in stage2['expected_exports'] if n.split('.', 1)[0] == unit],
                        'ready': False, 'accepted': False})
    available.add(unit)
controls = []
for unit in project['historical_lifecycle_and_audit_units']:
    if unit.endswith('_admission'):
        role, action = 'admission', 'Replace with reviewed host Linux admission/serial runner; no old process identity.'
    elif unit.endswith('_server'):
        role, action = 'server', 'Standalone fresh process lifetime requires explicit old/new lifecycle correspondence.'
    elif unit.endswith('_export_audit'):
        role, action = 'export_audit', 'Retain exact historical export statements; link separately reviewed fresh state/receipt audit.'
    elif unit == 'Native_core_audit':
        role, action = 'core_audit', 'Preserve exact source-axiom audit and fresh core receipt chain.'
    elif unit == 'Native_session_entry':
        role, action = 'session_entry', 'Replace persistent Dynlink entry with reviewed ordered direct-link prefix and fresh lifetime.'
    elif unit == 'Native_dynamic_restore_stage1_prestate':
        role, action = 'prestate', 'Capture fresh actual state; historical numerical prestate is not a future Linux observation.'
    else:
        raise ValueError('unclassified historical lifecycle unit: ' + unit)
    controls.append({'historical_unit': unit, 'role': role, 'required_correspondence': action,
                     'linux_runtime_unit': None, 'correspondence_accepted': False})
result = {
    'status': 'source_only_after_prospective242_reconstruction_design_v2',
    'preserved_v1_mapping_bug': 'Stage1 unqualified ledger names were not assigned to Source_success_refinement. V1 remains preserved; v2 derives all ownership from pinned historical producer and exact source arrays.',
    'ready': False, 'authorized': False, 'accepted': False, 'full_port_complete': False,
    'compiler_or_HOL_executed': False, 'active_build_or_native_evidence_read': False,
    'actual_accepted_prefix_at_design': 210, 'prospective_static32_prefix': 242,
    'static32_actual_result_sha256': None, 'static32_actual_ledger_sha256': None,
    'prospective_prefix_source_units': prefix,
    'remaining_mathematical_sources': 100, 'remaining_historical_expected_exports': 516,
    'recommended_next_cohort': 'static_next32', 'cohorts': cohorts,
    'minimal_first_source_closure': {'unit': cohorts[0]['source_order'][0], 'additional_sources': 1,
        'expected_exports': len(cohorts[0]['sources'][0]['exact_export_names']),
        'meaning': 'Recorded runtime/literal-open closure only. Prefer intact historical32 cohort to retain original134-export auditor.'},
    'registry_correspondence': {'historical_entries': 446, 'mathematical_sources': 342,
        'toolchain_and_core_entries': project['toolchain_and_core_units'], 'lifecycle_entries': controls,
        'linux_registry_count': None, 'literal_old_registry_identity_claimed': False,
        'accepted_correspondence': False},
    'stage2': {'source_order': stage2_order, 'sources': stage2_rows, 'source_count': 31,
        'original_load_units_including_controls': stage2['load_units'],
        'historical_interface_selection_count': len(stage2_build['selected_interfaces']),
        'historical_selected_interface_rows_sha256': encoded_sha(stage2_build['selected_interfaces']),
        'historical_declared_original_interfaces': sorted(stage2_build['declared_interfaces']),
        'historical_unknown_self_crc_units': [r['unit'] for r in stage2_build['selected_interfaces'] if r['expected_crc'] is None],
        'fresh_interface_strategy': 'Infer coherent fresh Linux interfaces; audit actual CMI/CMO CRC closure and implementation inclusion. Historical682-CMI strategy is a pinned reference, not fresh Linux evidence or authorization.',
        'expected_exports': stage2['expected_exports'], 'exact_export_quotation_table_sha256': encoded_sha(stage2['exact_export_quotations']),
        'expected_declaration_names': stage2['expected_declaration_names'],
        'expected_registration_witnesses': stage2['expected_registration_witnesses'],
        'expected_new_types': stage2['expected_new_types'],
        'fresh_prestate': None, 'generated_definition_delta': None, 'fresh_registry': None,
        'prospective_historical_registry481_accepted': False, 'ready': False, 'accepted': False},
    'required_gates': ['Actual static32 terminal result, full v3 audit, independent raw corroboration, durable archive and root acceptance before binding any next producer.',
        'Fresh compile namespace and inferred interface/CRC closure must be tested; runtime descriptors and literal opens do not prove all compiler dependencies.',
        'No historical CMO/CMI reuse or additional support initializer linking is authorized by this design.',
        'For every cohort: exact exports/hypotheses/free variables, source axioms, measured definitions, ordered prior rewrites/definitions, types/constants, complete receipt/resource/path inventories and same-process prefix replay.',
        'At342 mathematical sources, review explicit correspondence for every old446 registry entry, including55 toolchain/core and49 lifecycle units; counts alone establish no correspondence.',
        'Stage2 retains146 exact exports,37 declaration bindings,46 registration witnesses and3 new type names. Measure the actual generated state delta, never substitute37 or a historical prestate count.',
        'Stage3 and all GraphRecKit/general inductive/definition-fold/native/x64/final-port obligations remain separate.'],
    'input_pins': pins, 'generator_sha256': sha(__file__)}
assert len(controls) == 49 and len(project['toolchain_and_core_units']) == 55
assert len(stage2['expected_exports']) == 146 and len(stage2['expected_declaration_names']) == 37 and len(stage2['expected_registration_witnesses']) == 46
output = CLOUD / 'hol-after-242-reconstruction-design-v2.json'
with output.open('x') as stream:
    json.dump(result, stream, indent=2)
    stream.write('\n')
print(json.dumps({'status': result['status'], 'next_cohort': result['recommended_next_cohort'],
                  'remaining_sources': 100, 'remaining_exports': 516, 'stage2_sources': 31,
                  'output_sha256': sha(output)}))
