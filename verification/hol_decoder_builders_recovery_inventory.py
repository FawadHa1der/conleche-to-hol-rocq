"""Read-only proof preflight; creates only new recovery inventory artifacts.

Run inside the retained task container. Does not execute a proof or signal a
process. A fresh original-source integrated replay is still required.
"""
from pathlib import Path
import datetime
import hashlib
import json
import subprocess

R = Path('/work/port')
L = R / 'verification/logs'
B = Path('/tmp/conleche-field-debug')
OUT = L / 'hol-decoder-builders-cold-recovery-inventory.json'
LOADER = L / 'hol-decoder-builders-cold-recovery-loader.ml'
assert not OUT.exists() and not LOADER.exists(), 'Never overwrite recovery evidence.'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
artifacts, units, order, stages = {}, {}, [], []


def record(path, expected=None):
    path = Path(path)
    h = sha(path)
    assert expected is None or h == expected, (str(path), h, expected)
    artifacts[str(path)] = {'sha256': h, 'bytes': path.stat().st_size}
    return h


def receipt(name, expected=None):
    path = L / ('hol-' + name + '-checkpoint.json')
    record(path, expected)
    data = json.loads(path.read_text())
    for key in ['log', 'target_log', 'historical_interface_note']:
        if key in data and key + '_sha256' in data:
            p = Path(data[key])
            record(p if p.is_absolute() else R / p, data[key + '_sha256'])
    return data


def add(name, source, obj, source_hash, object_hash, origin, interface=None, interface_hash=None):
    source, obj = Path(source), Path(obj)
    interface = Path(interface) if interface else obj.with_suffix('.cmi')
    record(source, source_hash)
    record(obj, object_hash)
    record(R / 'hol-light' / (name.lower() + '.ml'), source_hash)
    record(interface, interface_hash)
    if name in units:
        assert units[name]['object_sha256'] == object_hash, name
        return
    units[name] = {'source': str(source), 'source_sha256': source_hash,
                   'object': str(obj), 'object_sha256': object_hash,
                   'interface': str(interface), 'interface_sha256': sha(interface),
                   'interface_hash_historically_recorded': interface_hash is not None,
                   'origin': origin}
    order.append(name)


common_path = Path('/tmp/hol-resume-common-frozen.json')
record(common_path, '4ee90f63eeefd844a873dff9ffa5f6a9006299b89bdb0c8ae2c2b770341bcdcc')
common = json.loads(common_path.read_text())
common_receipt = receipt('common-resume', '2f8eb82c3d5a9aaa401e4d980eb0f473cd5635a7138949008150c2248b4af886')
record(B / 'kernel', common['kernel_sha256'])
for name, entry in common['restoration_files'].items():
    add(name, entry['source'], entry['object'], entry['source_sha256'],
        entry['object_sha256'], 'common exact-source restoration')
stages.append({'name': 'common', 'proof_units': len(order), 'observed_seconds': common_receipt['elapsed_seconds']})

decoder_path = Path('/tmp/hol-decoder-extension-preflight.json')
record(decoder_path)
decoder = json.loads(decoder_path.read_text())
assert decoder['common_frozen_sha256'] == sha(common_path)
assert not decoder['missing'] and not decoder['outside']
clean = receipt('decoder-clean-resume', '1dce7fab42fabfacbed0cba7df09bb72a7946bfcd1517ae00497c2d61a1a499b')
fresh = {entry['unit']: entry for entry in decoder['fresh']}
start = len(order)
for name in decoder['order']:
    directory = Path('/tmp/conleche-decoder-clean-resume') if name in fresh else B
    source = directory / (name.lower() + '.ml')
    obj = source.with_suffix('.cmo')
    add(name, source, obj, decoder['files'][str(source)]['sha256'],
        decoder['files'][str(obj)]['sha256'], 'clean Decoder restoration',
        interface_hash=fresh[name]['files']['.cmi']['sha256'] if name in fresh else None)
stages.append({'name': 'decoder-clean', 'proof_units': len(order) - start, 'observed_seconds': clean['elapsed_seconds']})

previous = L / 'hol-decoder-clean-resume-checkpoint.json'
for stage in ['eta', 'eta2', 'iota', 'history', 'stage', 'construction', 'former', 'fields', 'containers', 'constructors', 'builders']:
    name = 'decoder-' + stage + '-warm'
    data = receipt(name)
    assert R / data['bootstrap_checkpoint'] == previous
    assert data['bootstrap_checkpoint_sha256'] == sha(previous)
    previous = L / ('hol-' + name + '-checkpoint.json')
    start = len(order)
    assert [e['unit'] for e in data['source_receipts']] == data['loaded_additions']
    for entry in data['source_receipts']:
        add(entry['unit'], entry['source'], entry['object'], entry['source_sha256'],
            entry['object_sha256'], stage, entry['interface'], entry['interface_sha256'])
        if 'receipt' in entry:
            record(R / entry['receipt'], entry['receipt_sha256'])
        for origin in entry.get('origins', []):
            record(R / origin['receipt'], origin['receipt_sha256'])
            if 'kernel_log' in origin:
                record(R / origin['kernel_log'], origin['kernel_log_sha256'])
    for helper, expected in data.get('helper_sha256', {}).items():
        record(R / helper if '/' in helper else L / helper, expected)
    stages.append({'name': stage, 'proof_units': len(order) - start, 'observed_seconds': data['elapsed_seconds']})
assert sha(previous) == '06ea3d23621162723e329b0ab05236f2acc19d9dd206b2f78fbf5248dc0ee780'
builders = data
linked = set(common['linked_units'])
loaded = set(linked)
for name in order:
    info = subprocess.check_output(['ocamlobjinfo', units[name]['object']], text=True)
    deps = info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split()
    assert set(deps) <= loaded, ('dependency order', name, sorted(set(deps) - loaded))
    units[name]['required_globals'] = deps
    loaded.add(name)
excluded = set(builders['baseline_units']) - loaded
assert len(excluded) == 14
assert all(n.endswith('_server') or n == 'Resume_load_common' for n in excluded), sorted(excluded)
assert loaded <= set(builders['baseline_units'])
server = L / 'hol-decoder-builders-warm-server.ml'
record(server, builders['server_source_sha256'])
record(Path('/tmp/conleche-decoder-builders/decoder_builders_server.cmo'), builders['server_object_sha256'])
record(Path('/tmp/conleche-decoder-builders/decoder_builders_server.cmi'))
for helper in ['hol_decoder_builders_recovery_inventory.py', 'hol_decoder_builders_cold_recovery.py']:
    record(R / 'verification' / helper)
for path in [Path('/usr/bin/ocamlrun'), Path('/usr/bin/ocamlc'), Path('/usr/bin/ocamlobjinfo')]:
    record(path)
snapshot_extras = {str(path): {'sha256': sha(path), 'bytes': path.stat().st_size}
                   for path in Path('/tmp').glob('hol-*')
                   if path.is_file() and path.suffix in ['.json', '.txt', '.py']}
record(L / 'hol-decoder-clean-resume-lineage.json')
record(L / 'hol-decoder-builders-warm-attempt01.json', builders['failed_attempt_sha256'])

proc = Path('/proc/43093')
cmdline = proc.joinpath('cmdline').read_bytes().replace(b'\0', b' ').decode()
assert str(B / 'kernel') in cmdline
stat = proc.joinpath('stat').read_text().rsplit(')', 1)[1].split()
children = proc.joinpath('task/43093/children').read_text().split()
assert not children and not (B / 'decoder-builders-active.pid').exists()
live = {'pid': 43093, 'cmdline': cmdline, 'start_ticks': int(stat[19]), 'children': children}
text = 'let () = List.iter (fun path -> Printf.printf "[BUILDERS COLD LOAD] %s\\n%!" path; Dynlink.loadfile path; Printf.printf "[BUILDERS COLD DONE] %s\\n%!" path) [\n'
text += ''.join(' ' + json.dumps(units[n]['object']) + ';\n' for n in order)
text += '];;\n'
LOADER.write_text(text)
record(LOADER)
report = {'status': 'read_only_inventory_passed_recovery_not_executed',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'preserved_live_parent': live, 'kernel': str(B / 'kernel'), 'kernel_sha256': common['kernel_sha256'],
          'linked_units': sorted(linked), 'load_order': order, 'units': units,
          'excluded_obsolete_control_units': sorted(excluded), 'old_baseline_count': len(builders['baseline_units']),
          'stages': stages, 'observed_total_seconds': round(sum(s['observed_seconds'] for s in stages), 2),
          'estimated_recovery_minutes': [50, 65], 'loader_source': str(LOADER),
          'server_template': str(server), 'artifacts': artifacts, 'snapshot_extra_artifacts': snapshot_extras,
          'snapshot_required': ['Entire persistent container filesystem, including /tmp and installed OCaml/HOL tools',
                                'The bind-mounted /work repository must be preserved separately'],
          'artifact_directories': sorted({str(Path(v[k]).parent) for v in units.values() for k in ['source', 'object', 'interface']}),
          'lineage_limit': builders['lineage_limit'], 'common_limitation': common['limitation'],
          'mandatory_final_replay': 'Final fresh original-name all-source integrated verification remains required. This restores the retained intermediate proof state only.'}
OUT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'proof_objects': len(order), 'linked_units': len(linked),
                  'old_control_units_omitted': len(excluded), 'artifacts': len(artifacts),
                  'observed_seconds': report['observed_total_seconds'], 'manifest': str(OUT), 'sha256': sha(OUT)}))
