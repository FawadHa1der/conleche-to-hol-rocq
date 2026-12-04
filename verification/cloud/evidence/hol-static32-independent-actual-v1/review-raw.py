#!/usr/bin/env python3
"""Independent streaming static32 source/raw-state/new-receipt corroboration.

No proof process, full auditor rerun, lock, native-stage access, or mutation of
existing evidence. Full inherited input/toolchain verification is bound to the
actually completed frozen8633 report. Archive binding is a later additive row.
"""
import ast
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import stat
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
B = Path('/workspace/.proof-native/hol-linux-static32-v1')
OLD = Path('/workspace/.proof-native/hol-linux-checked-parts4-v1')
HERE = Path(__file__).resolve().parent
PINS = {
    B / 'static32-result.json': 'd8095cd7a238210092cd36dafdfa244d41bbceda491d1bbf38384f993ca9f389',
    B / 'static32-ledger.json': 'ddbd51a5804cd364b10ae21f6f0c6fc180d4fe9f38f83af3ec77d71e566a77dd',
    OLD / 'checked_parts4-result.json': '9440745dedc549d6c48791f71d4bf20732819e299ae91b6933ae151885477e47',
    OLD / 'checked_parts4-ledger.json': '9f207d2a7e19e05929d0554216eb75247306d07be7b21044dd7cb910bc73afc0',
    C / 'static32-linux-plan-v1.json': '1652bf0ad4339cef0a97b359fa3cd08ecd61eaeaee4ea802d71c995fa7c67e3f',
    C / 'rebuild_hol_static32.py': '14a6cdb9e1c90d07eb51cb0bcb5389f8152d3ac2b803772d0cf155b8ae290445',
    C / 'review_hol_static32_v3.py': '8633f0f5f81c4aa229cc16d5a0177e35a7233c69a89a2a272f2058009697cc8f',
    C / 'evidence/hol-static32-completed-audit-v1/report.json': 'c0d8346622fba7fe0fa8c9941765a41ac6851f1c00a7d5fbbe7d0470cae99000',
    C / 'evidence/hol-independent-review/decode_foundation_expected.py': 'a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1',
}
SEEN = {}; BINDINGS = {}


def binding(p):
    s = p.lstat()
    return (s.st_dev, s.st_ino, stat.S_IFMT(s.st_mode), str(p.resolve()),
            os.readlink(p) if p.is_symlink() else None,
            (s.st_size, s.st_mtime_ns, s.st_ctime_ns) if not p.is_dir() else None)


def check(path, expected=None):
    p = Path(path)
    for q in [p, *p.parents]:
        now = binding(q)
        assert q not in BINDINGS or BINDINGS[q] == now, ('path changed', q)
        BINDINGS[q] = now
    with p.open('rb') as f:
        digest = hashlib.file_digest(f, 'sha256').hexdigest()
    assert expected is None or digest == expected, ('hash', p)
    assert p not in SEEN or SEEN[p] == digest, ('bytes changed', p)
    SEEN[p] = digest
    return digest


def js(path, expected=None):
    check(path, expected)
    with Path(path).open() as f:
        return json.load(f)


def mapping_sha(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def memory(m):
    room = m['host_available_bytes']
    for c in m['cgroups']:
        for limit in c['limits_bytes'].values():
            if limit is not None:
                room = min(room, max(0, limit-c['usage_bytes']))
    assert room == m['effective_headroom_bytes']
    return room


def prefix_and_rows(path, collect_static=False):
    """Stream 100MB logs; retain only this cohort's small final state rows."""
    check(path)
    prefix = hashlib.sha256(); count = 0; done = False; final_line = None
    rows = {'TYPE': [], 'CONSTANT': [], 'TERM': [], 'CLOSED': []}
    old_rows = {'TYPE': [], 'CONSTANT': [], 'TERM': []}
    exports = []; audit_markers = 0; final_markers = 0
    with Path(path).open() as f:
        for line in f:
            assert not any(bad in line for bad in ('Fatal error:', 'Error in included file', 'Exception:'))
            if not done:
                if line.startswith(('CLOUD_', '[NATIVE ')):
                    assert not line.startswith(('CLOUD_STATIC32', '[NATIVE STATIC32'))
                    prefix.update(line.encode()); count += 1
                if line.startswith('CLOUD_CHECKED_PARTS4_PASS '):
                    done = True
            for suffix in old_rows:
                if line.startswith('CLOUD_CHECKED_PARTS4_' + suffix + '\t'):
                    old_rows[suffix].append(line.rstrip('\n').split('\t')[1:])
            if collect_static and line.startswith('[NATIVE STATIC32 EXPORT] '):
                assert done and audit_markers == 0
                exports.append(line[len('[NATIVE STATIC32 EXPORT] '):].split())
            if line.startswith('[NATIVE STATIC32 EXPORT AUDIT PASS]'):
                assert done
                assert line.strip() == '[NATIVE STATIC32 EXPORT AUDIT PASS] closed_exports=137 exactly_three_source_axioms=true'
                audit_markers += 1
            if collect_static:
                for suffix in rows:
                    if line.startswith('CLOUD_STATIC32_' + suffix + '\t'):
                        assert audit_markers == 1 and final_markers == 0
                        rows[suffix].append(line.rstrip('\n').split('\t')[1:])
            if line.startswith('CLOUD_STATIC32_PASS '):
                final_markers += 1
            final_line = line.rstrip('\n')
    assert done
    if collect_static:
        assert audit_markers == final_markers == 1
        assert final_line == 'CLOUD_STATIC32_PASS exports=137 axioms=3 definitions=1555 rewrites=34 new_definitions=32'
    return prefix.hexdigest(), count, exports, rows, old_rows


def main():
    assert not (HERE / 'raw-review.json').exists()
    for path, digest in PINS.items():
        check(path, digest)
    check(Path(__file__))
    result = js(B / 'static32-result.json')
    assert result['status'] == 'fresh_static32_exact137_exports_and_state_extension_passed'
    assert result['port_proof_acceptance'] is False and result['full_port_complete'] is False
    assert result['historical_registry_identity_claimed'] is False
    assert result['historical_ordered_compiler_opens_recovered'] is False
    assert result['historical_mathematical_compile_argv_recovered'] is False
    assert result['baseline_project_units_replayed_if_passed'] == 242
    plan = js(C / 'static32-linux-plan-v1.json')
    for relative, digest in plan['source_and_helper_pins'].items():
        check(ROOT / relative, digest)
    audit_path = C / 'evidence/hol-static32-completed-audit-v1/report.json'
    audit = js(audit_path)
    assert audit['static32_result_sha256'] == PINS[B / 'static32-result.json']
    assert audit['static32_ledger_sha256'] == PINS[B / 'static32-ledger.json']
    assert audit['review_script_sha256'] == PINS[C / 'review_hol_static32_v3.py']
    execution = js(audit_path.with_name('execution.json'))
    assert execution['exit_code'] == 0 and execution['report_sha256'] == PINS[audit_path]
    assert execution['argv'][0:3] == ['python3', '-B', 'verification/cloud/review_hol_static32_v3.py']
    assert execution['argv'][-4:] == ['--static32-build', str(B), '--report', 'verification/cloud/evidence/hol-static32-completed-audit-v1/report.json']
    check(audit_path.with_name('outer.log'), execution['log_sha256'])
    outer_dir = C / 'evidence/hol-static32-actual-launch-v1'
    outer = js(outer_dir / 'outer-outcome.json'); collection = js(outer_dir / 'outer-session-collection.json')
    assert collection['arguments']['session_id'] == 52036 and collection['tool_result']['exit_code'] == 0
    assert json.loads(collection['tool_result']['output']) == outer and outer['outer_exit_code'] == 0
    check(outer['outer_log']); preflight = js(outer_dir / 'preflight.json')

    selection = js(ROOT / 'verification/logs/hol-native-static32-selection-v1.json')
    units = selection['topological_order']; assert len(units) == len(set(units)) == 32
    expected = js(ROOT / 'verification/logs/hol-native-static32-warm-attempt1-export-ledger.json', result['expected_export_ledger_sha256'])
    assert len(expected) == 137 and [r['name'] for r in expected] == plan['expected_export_names']
    auditor = ROOT / 'verification/logs/hol-native-static32-export-audit-v1.ml'
    text = auditor.read_text(); bindings = []
    array_pattern = re.compile(r'List\.map \(fun \(name,th\) -> \("(\w+)\." \^ name,th\)\) (\w+)\.(\w+);')
    arrays = array_pattern.findall(text); assert len(arrays) == 31
    for unit in units:
        source = ROOT / 'hol-light' / (unit.lower() + '.ml')
        row = next(r for r in selection['records'] if r['unit'] == unit)
        check(source, row['source_sha256']); check(B / source.name, row['source_sha256'])
        content = source.read_text()
        if unit == 'Source_basis_syntax':
            for name in ('SOURCE_BASIS_DECLARATIONS', 'SOURCE_BASIS_NAMES'):
                assert '"'+unit+'.'+name+'",'+unit+'.'+name in text
                assert re.search(r'\blet\s+'+name+r'\s*=', content)
                bindings.append(unit+'.'+name)
        else:
            matching = [(a, b, c) for a,b,c in arrays if a == unit]
            assert len(matching) == 1 and matching[0][1] == unit
            name = matching[0][2]
            body = re.search(r'\blet\s+'+name+r'\s*=\s*\[(.*?)\];;', content, re.S)
            assert body
            values = re.findall(r'"([A-Za-z0-9_]+)"\s*,\s*([A-Za-z0-9_]+)', body[1])
            assert values and all(a == b for a,b in values)
            bindings.extend(unit+'.'+a for a,b in values)
    assert bindings == [r['name'] for r in expected]
    for filename, source in [('static32_prestate.ml', C/'static32_prestate.ml'),
                             ('static32_ledger.ml', C/'static32_ledger.ml'),
                             ('native_static32_export_audit.ml', auditor)]:
        check(B/filename, check(source))

    previous = js(OLD / 'checked_parts4-result.json')
    old_ref = previous['commands'][-1]
    old_receipt = js(Path(old_ref['attempt'])/'receipt.json', '73041b92b98686ce75e8cc7c931e230e741cd34d123ab784df9f93e7383bf72d')
    old_log = Path(old_ref['attempt'])/'command.log'
    check(old_log, old_receipt['evidence_files']['command.log'])
    prefix_old, n_old, _, _, _ = prefix_and_rows(old_log)
    raw_log = Path(result['replay_attempt'])/'command.log'
    prefix_now, n_now, exports, rows, old_rows = prefix_and_rows(raw_log, True)
    assert (prefix_now, n_now) == (prefix_old, n_old) == ('090a83ff6a02ed847031159ce8f28afc85e90cc5cbadf8d101b1893848b2ffb9', 22841)
    assert exports == [[r['name'], r['conclusion_hex']] for r in expected]
    assert rows['CLOSED'] == [[r['name'], '0', '0'] for r in expected]
    decoder_path = C/'evidence/hol-independent-review/decode_foundation_expected.py'
    classes = [x for x in ast.parse(decoder_path.read_text()).body if isinstance(x, ast.ClassDef) and x.name == 'Decoder']
    assert len(classes) == 1
    namespace = {}; exec(compile(ast.Module(body=classes, type_ignores=[]), str(decoder_path), 'exec'), namespace)
    Decoder = namespace['Decoder']; sys.setrecursionlimit(10000)
    types = {}; constants = {}
    for i, row in enumerate(rows['TYPE']):
        assert len(row) == 3 and row[0] == str(i)
        name = bytes.fromhex(row[1]).decode('ascii'); assert name not in types
        types[name] = int(row[2]); assert types[name] >= 0
    def check_type(t):
        if t[0] == 'var': return
        assert t[0] == 'con' and t[1] in types and len(t[2]) == types[t[1]]
        for a in t[2]: check_type(a)
    for i, row in enumerate(rows['CONSTANT']):
        assert len(row) == 3 and row[0] == str(i)
        name = bytes.fromhex(row[1]).decode('ascii'); assert name not in constants
        value = bytes.fromhex(row[2]).decode('ascii'); parser = Decoder(value)
        constants[name] = parser.ty(); assert parser.i == len(value); check_type(constants[name])
    def instance(schema, actual, subst=None):
        subst = {} if subst is None else subst
        if schema[0] == 'var':
            if schema[1] in subst: assert subst[schema[1]] == actual
            else: subst[schema[1]] = actual
        else:
            assert schema[:2] == actual[:2] and len(schema[2]) == len(actual[2])
            for a,b in zip(schema[2],actual[2]): instance(a,b,subst)
    class Registered(Decoder):
        def ty(self):
            answer = super().ty(); check_type(answer); return answer
        def term(self):
            pos = self.i; answer = super().term()
            if self.text[pos] == 'c':
                name = Decoder(self.text[pos+1:]).atom(); assert name in constants
                instance(constants[name], answer[0])
            return answer
    def term(encoded, free):
        value = bytes.fromhex(encoded).decode('ascii'); p = Registered(value)
        ty, variables, _ = p.term()
        assert p.i == len(value) and ty == ('con','bool',()) and len(variables) == free
    for name, encoded in exports: term(encoded, 0)
    state = {k:[] for k in ('AXIOM','DEFINITION','REWRITE')}
    old_state = {k:[] for k in state}
    for kind,i,hyp,free,encoded in rows['TERM']:
        assert kind in state and i == str(len(state[kind])) and hyp == '0' and int(free) >= 0
        term(encoded,int(free)); state[kind].append((free,encoded))
    for kind,i,hyp,free,encoded in old_rows['TERM']:
        assert kind in old_state and i == str(len(old_state[kind])) and hyp == '0'
        old_state[kind].append((free,encoded))
    assert {k:len(v) for k,v in state.items()} == {'AXIOM':3,'DEFINITION':1555,'REWRITE':34}
    assert state['AXIOM'] == old_state['AXIOM'] and state['REWRITE'] == old_state['REWRITE']
    assert len(old_state['DEFINITION']) == 1523 and state['DEFINITION'][32:] == old_state['DEFINITION']
    for suffix in ('TYPE','CONSTANT'):
        assert {tuple(x[1:]) for x in old_rows[suffix]} <= {tuple(x[1:]) for x in rows[suffix]}
    assert (len(types),len(constants)) == (57,1663)

    generated = {p for row in result['commands'] for p in row['outputs']}
    growing = {p:h for p,h in result['inputs'].items() if p not in generated}
    resources = []; leaders = []; receipts = []
    assert len(result['commands']) == len(plan['recipe']) == 38
    for entry, recipe in zip(result['commands'], plan['recipe']):
        attempt = Path(entry['attempt']); r = js(attempt/'receipt.json', entry['receipt_sha256']); receipts.append(entry['receipt_sha256'])
        assert entry['label'] == recipe['label'] and r['command'] == entry['command'] == recipe['command']
        assert r['cwd'] == entry['cwd'] == str(B)
        assert r['status'] == entry['status'] == 'command_passed_not_proof_accepted' and r['exit_code'] == 0 and r['failure'] is None
        assert r['inputs'] == growing and mapping_sha(r['inputs']) == entry['inputs_sha256']
        assert r['outputs'] == entry['outputs'] and set(r['expected_outputs']) == set(recipe['outputs']) == set(r['outputs'])
        for p,h in r['outputs'].items(): check(p,h)
        growing.update(r['outputs'])
        check(r['executable']['path'],r['executable']['sha256'])
        assert r['executable'] == entry['executable'] and r['runner_sha256'] == entry['runner_sha256']
        check(C/'linux_job.py',r['runner_sha256'])
        for name,h in r['evidence_files'].items():
            assert Path(name).name == name; check(attempt/name,h)
        request = js(attempt/'request.json')
        for k in ('command','cwd','executable','inputs','expected_outputs','policy','runner_sha256'): assert request[k] == r[k]
        policy = r['policy']; assert policy['timeout_seconds'] == recipe['seconds']
        assert policy['rss_cap_bytes'] == 1073741824 and policy['reserve_bytes'] == 7516192768 and policy['sampling_seconds'] == 0.1
        admission = js(attempt/'admission.json'); final = js(attempt/'final-memory.json')
        assert memory(admission) >= 8589934592
        peak = 0; minimum = memory(admission); samples = 0; elapsed = -1
        def oom(snapshot):
            assert len(snapshot['cgroups']) == len(admission['cgroups'])
            for before, after in zip(admission['cgroups'],snapshot['cgroups']):
                assert before['path'] == after['path']
                for event in ('oom','oom_kill','oom_group_kill'): assert before['events'].get(event,0) == after['events'].get(event,0)
        with (attempt/'samples.jsonl').open() as f:
            for line in f:
                sample = json.loads(line); samples += 1
                assert elapsed <= sample['elapsed_seconds'] <= r['elapsed_seconds'] <= recipe['seconds']; elapsed = sample['elapsed_seconds']
                rss = sum(m['rss_bytes'] for m in sample['members']); room = memory(sample['memory'])
                assert rss <= policy['rss_cap_bytes'] and room >= policy['reserve_bytes']
                assert all(m['pgrp'] == r['leader']['pgrp'] for m in sample['members'])
                peak = max(peak,rss); minimum = min(minimum,room); oom(sample['memory'])
        oom(final)
        assert peak == r['sampled_peak_group_rss_bytes'] and minimum == r['minimum_headroom_bytes']
        leaders.append(r['leader'])
        resources.append({'label':entry['label'],'samples':samples,'elapsed_seconds':r['elapsed_seconds'],
                          'peak_rss_bytes':peak,'minimum_headroom_bytes':minimum})
    assert growing == result['inputs'] and receipts == audit['all_receipt_hashes']
    assert max(x['peak_rss_bytes'] for x in resources) == audit['maximum_sampled_group_rss_bytes']
    assert min(x['minimum_headroom_bytes'] for x in resources) == audit['minimum_effective_headroom_bytes']
    assert resources[-1]['elapsed_seconds'] == audit['runtime_elapsed_seconds']
    for path,digest in list(SEEN.items()):
        with path.open('rb') as f: assert hashlib.file_digest(f,'sha256').hexdigest() == digest
    for path,before in BINDINGS.items(): assert binding(path) == before
    output = {
        'schema':'hol_static32_independent_actual_raw_review_v1',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status':'raw_source_export_state_new_receipt_resource_corroboration_passed_pending_archive_binding',
        'reviewer':'/root/hol_audit', 'anchors':{str(p):h for p,h in PINS.items()},
        'files_independently_rehashed':{str(p):h for p,h in sorted(SEEN.items())},
        'exact_source_units':32,'exact_export_array_count':31,'direct_basis_bindings':2,'exact_closed_exports':137,
        'raw_conclusion_grammar_applications_types_registered_symbols_and_freevars_checked':True,
        'state_counts':{k:len(v) for k,v in state.items()},'new_definitions_observed':32,
        'registry_counts':{'types':len(types),'constants':len(constants)},
        'ordered_previous_axioms_rewrites_and_definition_tail_preserved':True,
        'prior_registry_entries_preserved':True,
        'same_process_prior_audit_line_count':n_now,'same_process_prior_audit_lines_sha256':prefix_now,
        'same_process_prior_audit_lines_equal_accepted_checked_parts4_runtime':True,
        'commands':38,'input_map_count':len(result['inputs']),'all_new_receipt_request_output_maps_chained':True,
        'resources':resources,'resource_samples':sum(r['samples'] for r in resources),
        'strict_completed_auditor_report_sha256':PINS[audit_path],
        'proof_processes_or_kernel_runs_launched':False,'proof_lock_acquired':False,'full_auditor_rerun':False,
        'memory_scope':'Raw118MB runtime logs hashed/parsed as streams; nested55MB ledger content hashed only. Only static32/checked4 rows retained. No whole prefix library reread.',
        'observed_reviewer_maxrss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        'inherited_scope':'Full inherited source/object/toolchain inventory, recursive predecessor chain and terminal directory guards remain bound to the actually completed frozen8633 auditor, not independently rerun here.',
        'reconstruction_scope':'Fresh mathematical prefix242 after exact prior210. Available original frontend opens retain original order; exact original32 source bodies and explicit source opens unchanged. No extra support objects. Complete historical compiler argv/namespace/registry identity remains unclaimed.',
        'historical_registry446_or_stage2_acceptance':False,'port_proof_acceptance':False,
        'full_port_complete':False,'bounded_acceptance_recommended':False,
        'pending':'Bind terminal preservation/archive/readback metadata before final bounded replay recommendation.',
    }
    path = HERE/'raw-review.json'
    with path.open('x') as f: json.dump(output,f,indent=2,sort_keys=True);f.write('\n')
    print(json.dumps({'report':str(path),'sha256':check(path),'samples':output['resource_samples'],
                      'paths':len(SEEN),'peak_reviewer_rss_kib':output['observed_reviewer_maxrss_kib']}))


if __name__ == '__main__': main()
