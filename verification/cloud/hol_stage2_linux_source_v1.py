"""Pure G04 source preparation/closure contract. This module cannot launch work.

The three process controls are templates until independently reviewed Linux
origin/provider and supervisor bindings exist. No old object/interface is read.
"""
import hashlib
import json
import math
from pathlib import PurePosixPath
import re
import shlex

DESIGN_SHA = '00bf1ccf826d14bf2ebe12d3f76e78a9521a27a06db44bf37ff35b5b115fb7db'
DESIGN_REVIEW_SHA = 'b3aea321e3d7dad5c708eb66d55561c9c271509bae83522f1dc97799d9188d58'
AUDIT_SHA = '2d59cd998eb5f2449b3a5aded8e559fdf41d4bd478cfadccad82928102cae084'
INVENTORY_SHA = '2d702c62a256542c92e2f44ba98e1a659f4a8d7886579a234dd45f3a77f32b01'
BOOTSTRAP = 'Native_dynamic_restore_stage2_linux_baseline'
CONTROLS = ('Native_dynamic_restore_stage2_admission', 'Native_dynamic_restore_stage2_server')
HELPERS = {
    'rebuild_hol_remaining100_v3.py': '1852e383b43603108164c4af5525afd8f4b6d0d233d0e562cec87645f4a9f011',
    'hol_remaining100_contract_v1.py': '1dd1ec0a0e8a04d1028ba4d528bee03c079ac7d457d80f814fedaeb39e3e2d23',
    'hol_remaining100_snapshot_v2.py': '33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa',
    'hol_remaining100_evidence_v3.py': 'b114c248e6b30c1b3f8c266684eee692cc1cc1e3e5493b8762dc1308329bd18a',
    'review_hol_remaining100_v3.py': '20689f1ac7506fbc8303c5910b103dd73315da8946b51ef9cfd882e8378d5c69',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}
ANCHORS = ('accepted342_origin', 'accepted342_result', 'accepted342_ledger',
           'accepted342_complete_terminal_review', 'current_toolchain_frame',
           'complete_provider_metadata', 'fresh_interfaces', 'fresh_objects',
           'baseline_registry_R0', 'actual_state_delta', 'supervisor_source_review',
           'actual_runtime_receipt', 'actual_terminal_lineage', 'independent_result_review')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    require(type(data) is bytes, 'exact source bytes required')
    return hashlib.sha256(data).hexdigest()


def strict_json(data):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, 'duplicate JSON key')
            out[key] = value
        return out
    def invalid(value):
        raise ValueError('nonfinite JSON number')
    def finite(value):
        number = float(value)
        require(math.isfinite(number), 'nonfinite JSON number')
        return number
    return json.loads(data, object_pairs_hook=pairs, parse_constant=invalid,
                      parse_float=finite)


def digest(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'invalid SHA256')
    return value


def absolute(value):
    require(type(value) is str, 'path must be a string')
    path = PurePosixPath(value)
    require(path.is_absolute() and str(path) == value and '..' not in path.parts,
            'noncanonical absolute path')
    require(not any(c in value for c in '\n\r\t\x00'), 'path control character')
    return path


def source_plan(inventory_bytes, audit_bytes, source_bytes, template_bytes):
    """Return inert source inventory; inputs are caller-supplied repository bytes."""
    require(sha(inventory_bytes) == INVENTORY_SHA, 'wrong reviewed inventory')
    require(sha(audit_bytes) == AUDIT_SHA, 'wrong exact audit contract')
    inventory = strict_json(inventory_bytes)
    audit = strict_json(audit_bytes)
    loads = inventory['loads']
    require(len(loads) == len({r['unit'] for r in loads}) == 35, 'wrong load census')
    require([r['unit'] for r in loads] == audit['exact_load_order'], 'changed exact load order')
    require(set(source_bytes) == {r['source'] for r in loads}, 'extra/missing source input')
    require(set(template_bytes) == {*CONTROLS, BOOTSTRAP}, 'wrong process template set')
    opens = {r['unit']: r['historical_ordered_command_opens'] for r in inventory['stage2_dependency_records']}
    rows = []
    for row in loads:
        require(sha(source_bytes[row['source']]) == row['sha256'], 'changed historical source')
        is_control = row['unit'] in CONTROLS
        rows.append({'unit': row['unit'], 'order': row['order'],
                     'preserved_source': None if is_control else row['source'],
                     'preserved_source_sha256': None if is_control else row['sha256'],
                     'historical_source': row['source'], 'historical_source_sha256': row['sha256'],
                     'template_sha256': sha(template_bytes[row['unit']]) if is_control else None,
                     'opens': opens.get(row['unit'], [] if is_control else ['Hol_fast','Con_leche']),
                     'preprocess': row['unit'] not in CONTROLS and row['unit'] != 'Native_dynamic_restore_stage2_prestate',
                     'actual_cmi': None, 'actual_cmo': None})
    require(sum(r['preserved_source'] is not None for r in rows) == 33, 'wrong preserved33 census')
    return {'schema': 'hol_stage2_linux_source_v1', 'design_sha256': DESIGN_SHA,
            'design_review_sha256': DESIGN_REVIEW_SHA, 'audit_contract_sha256': AUDIT_SHA,
            'load_rows': rows, 'bootstrap': {'unit': BOOTSTRAP, 'template_sha256': sha(template_bytes[BOOTSTRAP])},
            'new_compiles': 36, 'links': 1, 'baseline_replays': 1, 'dynamic_loads': 35,
            'registry_rule': 'measured R0 plus exact ordered35; no historical numeric count',
            'anchors': dict.fromkeys(ANCHORS), 'helpers': HELPERS,
            'policy': {'compile_link_seconds': 90, 'metadata_seconds': 30,
                       'runtime_seconds': 1200, 'generation_seconds': 7200,
                       'rss_cap_bytes': 2**30, 'reserve_bytes': 7*2**30,
                       'disk_floor_bytes': 8*2**30, 'sampling_seconds': '0.1'},
            'source_candidate_ready': False, 'execution_authorized': False,
            'proof_acceptance': False, 'full_port_complete': False}


def ocaml_string(value):
    require(type(value) is str and value.isascii(), 'ASCII configuration required')
    require(not any(ord(c) < 32 or ord(c) == 127 for c in value), 'control character in configuration')
    return '"' + value.replace('\\', '\\\\').replace('"', '\\"') + '"'


def render_controls(plan, templates, configuration):
    """In-memory rendering only. No concrete configuration is admitted here."""
    require(set(configuration) == {'run_directory', 'nonce', 'request_sha256', 'object_paths'}, 'closed control configuration')
    directory = str(absolute(configuration['run_directory']))
    require(re.fullmatch('[0-9a-f]{64}', configuration['nonce']) is not None, 'fresh 256-bit nonce syntax')
    digest(configuration['request_sha256'])
    objects = configuration['object_paths']
    require(type(objects) is list and len(objects) == len(set(objects)) == 35, 'exact35 distinct objects')
    for path, row in zip(objects, plan['load_rows']):
        p = absolute(path)
        require(p.name == row['unit'].lower()+'.cmo', 'wrong ordered dynamic unit path')
    configuration_source = '\n'.join([
        'let directory = '+ocaml_string(directory),
        'let nonce = '+ocaml_string(configuration['nonce']),
        'let request_digest = '+ocaml_string(configuration['request_sha256']),
        'let object_paths = ['+';'.join(ocaml_string(p) for p in objects)+']',
    ])
    result = {}
    for unit, content in templates.items():
        expected = plan['bootstrap']['template_sha256'] if unit == BOOTSTRAP else next(r['template_sha256'] for r in plan['load_rows'] if r['unit'] == unit)
        require(sha(content) == expected and content.count(b'@@CONFIG@@') == 1, 'changed control template')
        result[unit.lower()+'.ml'] = content.replace(b'@@CONFIG@@', configuration_source.encode())
    require(len(result) == 3, 'wrong rendered control census')
    return result


def recipe(plan, accepted100_recipe, old_environment, build, prefix, core, stdlib, package_dirs, ancestor_builds, dynlink_archive):
    """Derive candidate36 compile +1 link commands from the accepted recipe.

    The caller must independently validate the complete old106 receipt chain,
    its exact recipe/environment and current bytes with review_v3/snapshot_v2.
    Returning argv supplies no provenance or permission to execute it.
    """
    build = absolute(build); prefix = absolute(prefix); stdlib = absolute(stdlib)
    core = absolute(core); dynlink_archive = absolute(dynlink_archive)
    require(prefix in stdlib.parents and prefix in dynlink_archive.parents and dynlink_archive.name == 'dynlink.cma', 'provider outside selected prefix')
    dirs = {k: absolute(v) for k,v in package_dirs.items()}
    require(all(prefix in p.parents for p in dirs.values()), 'package outside selected prefix')
    oldlinks = [r for r in accepted100_recipe if r['label'] == 'link']
    require(len(accepted100_recipe) == 106 and len(oldlinks) == 1, 'wrong accepted100 recipe')
    old = oldlinks[0]['command']; start = old.index('zarith.cma')+1
    objects = old[start:-2]
    require(old[start-2:start] == ['unix.cma','zarith.cma'] and old[-2] == '-o', 'wrong original library/object split')
    require(objects and len(objects) == len(set(objects)), 'duplicate prior objects')
    for path in objects:
        require(absolute(path).suffix == '.cmo', 'non-object prior link member')
    env = dict(old_environment)
    require(set(env) == {'PATH','OCAMLLIB','OCAMLPATH','CAML_LD_LIBRARY_PATH','HOLLIGHT_DIR','HOME','TMPDIR','LANG','LC_ALL','TZ'}, 'wrong exact child environment')
    env.update(HOME=str(build/'runtime-home'), TMPDIR=str(build/'runtime-tmp'))
    require(env['HOLLIGHT_DIR'] == str(core), 'changed core parser home')
    wrapper = ['/usr/bin/env','-i']+[k+'='+v for k,v in sorted(env.items())]
    include = ['-I',str(stdlib),'-I',str(stdlib/'unix'),'-I',str(dirs['zarith']),'-I',str(dynlink_archive.parent)]
    for directory in ancestor_builds:
        include += ['-I',str(absolute(directory))]
    include += ['-I',str(build)]
    pp = shlex.join([str(prefix/'bin/camlp5r'),'-I',str(dirs['camlp5']),'pa_lexer.cmo','pa_extend.cmo','q_MLast.cmo','-I',str(core),'pa_j.cmo'])
    rows = []
    for row in [{'unit':BOOTSTRAP,'opens':[],'preprocess':False}]+plan['load_rows']:
        name = row['unit'].lower(); args = ['-w','-a',*include]
        for opened in row['opens']:
            args += ['-open',opened]
        if row['preprocess']:
            args += ['-pp',pp]
        rows.append({'label':'compile_'+row['unit'], 'command':wrapper+[str(prefix/'bin/ocamlc'),*args,'-c',name+'.ml','-o',name+'.cmo'],
                     'underlying_executable':str(prefix/'bin/ocamlc'),'child_environment':env,
                     'outputs':[str(build/(name+'.cmo')),str(build/(name+'.cmi'))],'seconds':90})
    rows.append({'label':'link','command':wrapper+[str(prefix/'bin/ocamlc'),*include,'unix.cma','zarith.cma',str(dynlink_archive),*objects,str(build/(BOOTSTRAP.lower()+'.cmo')),'-o','stage2-baseline.byte'],
                 'underlying_executable':str(prefix/'bin/ocamlc'),'child_environment':env,
                 'outputs':[str(build/'stage2-baseline.byte')],'seconds':90})
    require(len(rows) == 37, 'wrong compile/link census')
    return {'compile_and_link': rows, 'prior_link_object_order': objects,
            'dynamic_load_object_order':[str(build/(r['unit'].lower()+'.cmo')) for r in plan['load_rows']],
            'metadata_commands':None, 'runtime_supervisor_command':None,
            'execution_authorized':False}


def provider_closure(metadata, baseline_order, load_order):
    """Pure check of FUTURE independently extracted, authenticated metadata.

    Descriptor authentication and extraction are intentionally NOT fabricated:
    this predicate validates only the supplied normalized relation. The binding
    reviewer must bind every descriptor to actual raw metadata bytes and exact
    provider files/archives, standard runtime builtins and shared libraries.
    """
    require(type(metadata) is list and metadata, 'missing provider metadata')
    providers = {}
    for row in metadata:
        require(set(row) == {'unit','cmi_sha256','cmi_crc','object_sha256','object_crc','imports','globals','primitives','shared_libraries','origin'}, 'wrong provider descriptor fields')
        unit = row['unit']; require(type(unit) is str and re.fullmatch('[A-Z][A-Za-z0-9_]*',unit), 'invalid provider unit')
        require(unit not in providers, 'ambiguous/shadowed provider')
        require(row['origin'] in ('accepted342','toolchain','fresh36'), 'unknown provider origin')
        digest(row['cmi_sha256']); digest(row['object_sha256'])
        require(type(row['cmi_crc']) is str and re.fullmatch('[0-9a-f]{32}',row['cmi_crc']) and row['cmi_crc'] == row['object_crc'], 'own fresh CMI/CMO CRC mismatch')
        require(type(row['imports']) is dict, 'invalid exact imports')
        for field in ('globals','primitives','shared_libraries'):
            require(type(row[field]) is list and all(type(x) is str for x in row[field]) and len(row[field]) == len(set(row[field])), 'invalid dependency list')
        providers[unit] = row
    require(len(baseline_order) == len(set(baseline_order)) and len(load_order) == len(set(load_order)) == 35 and not set(baseline_order)&set(load_order), 'duplicate initialized unit')
    require('Dynlink' in baseline_order and BOOTSTRAP == baseline_order[-1], 'missing authenticated Dynlink/bootstrap initializer')
    for row in metadata:
        for name, crc in row['imports'].items():
            require(name in providers and providers[name]['cmi_crc'] == crc, 'unresolved interface import CRC')
    available = set()
    for name in baseline_order + load_order:
        require(name in providers and set(providers[name]['globals']) <= available, 'unresolved or out-of-order initialized global')
        available.add(name)
    return {'baseline_registry_R0': list(baseline_order),
            'terminal_registry': list(baseline_order)+list(load_order),
            'provider_units': sorted(providers), 'actual_authentication':False,
            'proof_acceptance':False,'full_port_complete':False}


def require_runtime_ready(plan):
    # This source revision intentionally cannot be made runnable by filling
    # JSON fields: its separately reviewed serial runtime supervisor is absent.
    raise ValueError('runtime supervisor source extension and independent review required; no generic linux_job process-group bypass')
