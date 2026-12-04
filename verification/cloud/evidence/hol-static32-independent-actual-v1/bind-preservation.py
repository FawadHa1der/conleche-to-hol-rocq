#!/usr/bin/env python3
"""Bind the independent raw review, terminal strict audit and whole archive."""
import collections
import datetime
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
HERE = Path(__file__).resolve().parent
P = C / 'evidence/hol-static32-actual-preservation-v1'
B = Path('/workspace/.proof-native/hol-linux-static32-v1')
E = Path('/workspace/.proof-native/hol-linux-static32-evidence-v1')
PINS = {
    HERE/'raw-review.json': 'dd58b625a89b6e451be36ad0cd468605644266dda785fc11b612aee7162daab8',
    C/'evidence/hol-static32-completed-audit-v1/report.json': 'c0d8346622fba7fe0fa8c9941765a41ac6851f1c00a7d5fbbe7d0470cae99000',
    P/'archive-manifest.json': 'e89dd80bb11efb83650bb159add1205e2207c299d50af8b8a98823b561d36db7',
    P/'preservation-collection.json': '88387417031840b17cfa2b9febd08ebf97127ebb8d6d735715f3879a07325030',
}
SEEN = {}


def sha(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def check(p, expected=None):
    p = Path(p); h = sha(p)
    assert expected is None or h == expected, p
    assert p not in SEEN or SEEN[p] == h, p
    SEEN[p] = h
    return h


def read(p, expected=None):
    check(p,expected)
    return json.loads(Path(p).read_text())


def ref(row):
    return read(row['path'],row['sha256'])


def main():
    out = HERE/'review.json'; assert not out.exists()
    check(__file__)
    for p,h in PINS.items(): check(p,h)
    raw = read(HERE/'raw-review.json'); audit = read(C/'evidence/hol-static32-completed-audit-v1/report.json')
    manifest = read(P/'archive-manifest.json'); collection = read(P/'preservation-collection.json')
    assert raw['status'].startswith('raw_source_export_state_new_receipt_resource_corroboration_passed')
    assert audit['status'] == 'actual_static32_exact137_exports_and_full_receipt_chain_verified'
    assert collection['exit_code'] == 0 and collection['archive_manifest']['sha256'] == PINS[P/'archive-manifest.json']
    check(collection['preservation_log']['path'],collection['preservation_log']['sha256'])
    stage = json.loads(Path(collection['preservation_log']['path']).read_text().splitlines()[-1])
    assert stage['stage'] == 'complete' and stage['manifest'] == collection['archive_manifest']
    assert stage['archive'] == manifest['archive']
    assert manifest['archive']['sha256'] == '1478405ab93a7b298f313d3ad22824f45428c67ce2d7c1dd3817e1a5a5b83093'
    archive = Path(manifest['archive']['path'])
    assert archive.stat().st_size == manifest['archive']['bytes'] == 46469320
    check(archive,manifest['archive']['sha256'])
    before = ref(manifest['inventory_before']); after = ref(manifest['inventory_after'])
    assert before == after and manifest['inventory_before']['sha256'] == manifest['inventory_after']['sha256']
    entries = before['entries']; assert len(entries) == 748
    assert len(entries)+1 == manifest['archive_member_count'] == 749
    assert sum(v['size'] for v in entries.values() if v['kind']=='file') == manifest['readback_regular_bytes'] == 469620243
    assert dict(collections.Counter(v['kind'] for k,v in entries.items() if k.startswith('generation/build'))) == manifest['build_counts'] == {'directory':1,'file':109}
    assert dict(collections.Counter(v['kind'] for k,v in entries.items() if k.startswith('generation/evidence'))) == manifest['evidence_counts'] == {'directory':39,'file':228}
    assert sum(k.startswith('external/') for k in entries) == manifest['external_source_control_file_count'] == 371
    for root,prefix in ((B,'generation/build'),(E,'generation/evidence')):
        assert {str(root),*[str(p) for p in root.rglob('*')]} == {v['original_path'] for k,v in entries.items() if k.startswith(prefix)}
    by_path = {v['original_path']:v for v in entries.values()}
    for p,h in raw['files_independently_rehashed'].items():
        if p in by_path and by_path[p]['kind']=='file': assert by_path[p]['sha256'] == h
    scope = ref(manifest['preservation_scope']); references = ref(manifest['recorded_input_references'])
    check(manifest['preservation_script']['path'],manifest['preservation_script']['sha256'])
    result = read(B/'static32-result.json',scope['anchors']['static32-result.json'])
    check(B/'static32-ledger.json',scope['anchors']['static32-ledger.json'])
    assert scope['completed_root_audit']['sha256'] == PINS[C/'evidence/hol-static32-completed-audit-v1/report.json']
    assert scope['anchors']['static32-result.json'] == audit['static32_result_sha256']
    assert scope['anchors']['static32-ledger.json'] == audit['static32_ledger_sha256']
    assert scope['command_receipts'] == raw['commands'] == audit['command_count'] == 38
    assert scope['recorded_export_count'] == raw['exact_closed_exports'] == audit['export_count'] == 137
    assert scope['recorded_new_definition_count'] == raw['new_definitions_observed'] == audit['new_definitions_observed'] == 32
    assert (scope['predecessor_project_prefix'],scope['bounded_project_prefix']) == (210,242)
    assert references['all_recorded_inputs_sha256'] == result['inputs']
    assert references['recorded_input_count'] == raw['input_map_count'] == 3754
    assert len(references['not_copied_input_references']) == 3311
    assert references['prefix_recorded_inputs_count'] == 2546
    assert all(result['inputs'][p] == h for p,h in references['not_copied_input_references'].items())
    assert all(p not in by_path for p in references['not_copied_input_references'])
    for key in ('archive_complete_member_set_equal','archive_all_regular_file_bytes_rehashed',
                'archive_modes_uid_gid_mtime_and_symlink_targets_checked','before_after_byte_and_identity_inventory_equal',
                'whole_current_build_and_all38_attempts_included'):
        assert manifest[key] is True
    assert manifest['installed_prefix_or_prior_binary_generations_duplicated'] is False
    for p,h in SEEN.items(): assert sha(p)==h,p
    report = {
        'schema':'hol_static32_independent_bounded_replay_acceptance_review_v1',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'reviewer':'/root/hol_audit','status':'bounded_static32_replay_acceptance_recommended',
        'bounded_replay_acceptance_recommended':True,
        'anchors':{str(p):h for p,h in sorted(SEEN.items())},
        'raw_review_sha256':PINS[HERE/'raw-review.json'],
        'strict_completed_audit_sha256':PINS[C/'evidence/hol-static32-completed-audit-v1/report.json'],
        'preservation_manifest_sha256':PINS[P/'archive-manifest.json'],
        'archive_sha256':manifest['archive']['sha256'],
        'source_units':32,'predecessor_mathematical_units':210,'fresh_mathematical_prefix':242,
        'exact_closed_exports':137,'state_counts':{'AXIOM':3,'DEFINITION':1555,'REWRITE':34},
        'new_definitions_observed':32,'type_registry_entries':57,'constant_registry_entries':1663,
        'all_previous_1523_definitions_retained_as_ordered_tail':True,
        'old_axioms_rewrites_and_registry_entries_preserved':True,
        'prior_raw_audit_lines_exactly_replayed':22841,
        'actual_recipe_commands':38,'resource_samples_independently_checked':3136,
        'runtime_seconds':321.63315272800173,'maximum_sampled_group_rss_bytes':256397312,
        'minimum_effective_headroom_bytes':26157174784,
        'review_scope':[
            'Independent source binding of31 original theorem arrays and2 direct basis values to exact137 historical conclusion encodings; all exports have no hypotheses/free term variables.',
            'Independent frozen-decoder checks of137 exports and1592 state conclusions: complete structural parsing, application typing, declared type arities, registered constant instances and exact free-variable counts.',
            'Streaming equality of22,841 raw prior audit lines to accepted checked_parts4 run, plus ordered axiom/rewrite equality, old definition tail and type/constant registry extension.',
            'All38 exact new recipe/request/receipt/output-map chains and sampled resources independently recomputed. Full3754 inherited artifact/toolchain inventory and recursive prior audit remain anchored to completed frozen8633 report, not rerun.',
            'Whole archive compressed bytes independently hashed; all749 member/469620243-byte inventory, before/after equality, source/report/receipt identity and3754 reference-map bindings checked. Streaming archive readback is the completed preserver result whose source was reviewed; this final binder does not repeat469MB decompression.',
        ],
        'limits':[
            'Compiler namespaces are a documented reconstruction using available original frontend opens in original order. No complete historical compile argv/object interface/registry identity is claimed.',
            'Accepted scope is fresh mathematical prefix242, not historical registry324/446, stage2/3 or any full upstream correspondence.',
            'Installed prefix and prior binary generations are referenced by exact hashes, not duplicated inside this generation archive.',
            'No proof/kernel/native job, full completed auditor rerun, lock, source edit, new success certificate or reusable origin was created by this independent review.',
            'Finite hash/path observations and resource samples are not atomic concurrent-write guarantees, hard memory reservations or unsampled-peak claims.',
        ],
        'blocking_findings':[], 'historical_registry446_or_stage2_acceptance':False,
        'proof_acceptance':False,'port_proof_acceptance':False,'full_port_complete':False,
        'certificate_issued':False,'proof_processes_launched':False,'proof_lock_acquired':False,
        'conagua_active_stage_accessed':False,
    }
    with out.open('x') as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
    print(json.dumps({'report':str(out),'sha256':sha(out),'archive_sha256':manifest['archive']['sha256']}))


if __name__ == '__main__': main()
