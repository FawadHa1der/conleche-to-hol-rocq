"""Authorized source-byte capture/census only; not a native stage or worker.

Reads only the exact inventory-listed upstream .lean and lakefile.toml paths.
Creates exclusive plain snapshots, never an archive, build, tool observation,
process scan, proof lock or source modification. Header/body/runtime scopes are
kept separate. Any unsupported header leaves the coverage gate false.
"""
import ast
import contextlib
import dataclasses
import datetime
import fcntl
import functools
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import socket
import stat
import subprocess
import sys
import tomllib
import traceback
import types
from unittest.mock import patch

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-header-census-v1'
CONTROLS = {
    'native-challenge-scope-root-design-direction-v1.json': '9e97afd464413ebc71a505ac117c8106212501910d1029521033bd5a7c94bbfe',
    'native-challenge-scope-source-investigation-v1.json': 'f13051e486f1f868146bce2eedbf7277b82794234d19762c3a4d1374f7433181',
    'native-challenge-scope-independent-design-review-v1.json': 'a4257073c5037ff3bcfbc63612ec6cd03df75110c4cf9796c18efc08df0975b9',
    'native_helper_artifact_contract_v2.py': '18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133',
    'native_helper_semantics_core_v2.py': '072ce3a995bcf0052df53a2e155a6cee70242ce0609eb04084cec14a1f1b108b',
    'evidence/native-staging-v1/con-leche-source-inventory.json': 'f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36',
    'evidence/native-staging-v1/con-agua-source-inventory.json': 'fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b',
}
PROJECTS = [('conleche', 'con-leche', 915), ('conagua', 'con-agua', 2292)]
PATHS = {}
FORBIDDEN = []


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def strict_json(raw):
    def pairs(items):
        result = {}
        for name, value in items:
            require(name not in result, 'duplicate JSON key')
            result[name] = value
        return result
    def constant(value):
        raise ValueError('nonfinite JSON constant: '+value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)


def identity(path):
    value = path.lstat()
    kind = stat.S_IFMT(value.st_mode)
    require(kind in (stat.S_IFDIR, stat.S_IFREG, stat.S_IFLNK), 'special source path: '+str(path))
    return {'device': value.st_dev, 'inode': value.st_ino, 'kind': kind,
            'mode': stat.S_IMODE(value.st_mode), 'uid': value.st_uid, 'gid': value.st_gid,
            'link_target': os.readlink(path) if kind == stat.S_IFLNK else None,
            'size': value.st_size if kind != stat.S_IFDIR else None,
            'mtime_ns': value.st_mtime_ns if kind != stat.S_IFDIR else None,
            'ctime_ns': value.st_ctime_ns if kind != stat.S_IFDIR else None,
            'nlink': value.st_nlink if kind != stat.S_IFDIR else None}


def bind(path):
    require(path.is_absolute() and '..' not in path.parts, 'noncanonical source path')
    canonical = path.resolve(strict=True)
    for item in dict.fromkeys((path, *path.parents, canonical, *canonical.parents)):
        observation = {'identity': identity(item), 'resolved_path': str(item.resolve(strict=True))}
        key = str(item)
        if key in PATHS:
            require(PATHS[key] == observation, 'source path identity changed: '+key)
        PATHS[key] = observation
    return canonical


def guarded_read(path, expected, source_root=None):
    canonical = bind(path)
    if source_root is not None:
        root = bind(source_root)
        require(canonical.is_relative_to(root), 'source alias escapes selected root')
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode), 'source must be a regular lexical file: '+str(path))
    require(canonical == path, 'unselected source file alias: '+str(path))
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        opened = os.fstat(fd)
        require(stat.S_ISREG(opened.st_mode), 'source opened nonregular')
        fields = lambda s: (s.st_dev,s.st_ino,s.st_mode,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_nlink,s.st_uid,s.st_gid)
        require(fields(opened) == fields(before), 'source changed before read')
        with os.fdopen(fd, 'rb') as stream:
            fd = None
            raw = stream.read()
            after = os.fstat(stream.fileno())
        require(fields(after) == fields(opened), 'source changed during read')
    finally:
        if fd is not None:
            os.close(fd)
    bind(path)
    require(digest(raw) == expected, 'pinned source bytes differ: '+str(path))
    return raw


def fsync_dir(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def write_exclusive(relative, raw):
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    os.chmod(path, 0o444)
    fsync_dir(path.parent)
    return path


def save(relative, value):
    return write_exclusive(relative, (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())


def deny(label):
    def refusal(*args, **kwargs):
        FORBIDDEN.append(label)
        raise RuntimeError('forbidden source-census operation: '+label)
    return refusal


@contextlib.contextmanager
def no_operations(filesystem=False):
    names = ['subprocess.Popen','subprocess.run','subprocess.call','subprocess.check_call','subprocess.check_output',
             'os.system','os.fork','os.posix_spawn','os.kill','os.killpg','fcntl.flock','fcntl.lockf',
             'socket.socket','socket.create_connection']
    if filesystem:
        names += ['builtins.open','io.open','os.open','os.stat','os.lstat','os.scandir','os.listdir','os.walk',
                  'os.readlink','os.access','os.mkdir','os.makedirs','os.unlink']
    with contextlib.ExitStack() as guards:
        for name in names:
            guards.enter_context(patch(name, side_effect=deny(name)))
        yield


def parser_modules(controls):
    modules = []
    for label, file in [('ordinary', 'native_helper_artifact_contract_v2.py'), ('selected', 'native_helper_semantics_core_v2.py')]:
        module = types.ModuleType('native_explicit_census_'+label)
        module.__file__ = str(C/file)
        sys.modules[module.__name__] = module
        with no_operations(filesystem=True):
            exec(compile(controls[file], module.__file__, 'exec'), module.__dict__)
        modules.append(module)
    ordinary, selected = modules
    tree = ast.parse(controls['native_helper_semantics_core_v2.py'])
    function = next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name == 'parse_header')
    require(isinstance(function.body[-1],ast.Return), 'unexpected selected parser final return')
    old_return = ast.dump(function.body[-1].value, include_attributes=False)
    require(old_return == ast.dump(ast.parse('Header(is_module, prelude, tuple(imports))',mode='eval').body,include_attributes=False), 'changed selected parser return expression')
    function.name = 'parse_header_with_endpoint'
    function.body[-1].value = ast.Tuple(elts=[function.body[-1].value,ast.Name(id='pos',ctx=ast.Load())],ctx=ast.Load())
    ast.fix_missing_locations(function)
    endpoint_source = ast.unparse(function)+'\n'
    with no_operations(filesystem=True):
        exec(compile(ast.Module(body=[function],type_ignores=[]), '<selected-parser-endpoint-return-only>', 'exec'), selected.__dict__)
    return ordinary, selected, endpoint_source


def calculate(raw, ordinary, selected):
    output = {'ordinary':None,'selected':None,'errors':[],'coverage_passed':False,
              'body_parsed':False,'actual_Lean_parser_executed':False}
    with no_operations(filesystem=True):
        text = raw.decode('utf-8',errors='strict')
        try:
            parsed = ordinary.header(raw)
            end = parsed['header_end']
            output['ordinary'] = {'module':parsed['module'],'imports':[list(n) for n in parsed['imports']],
                                  'header_end_character':end,'header_end_byte':len(text[:end].encode())}
        except Exception as error:
            output['errors'].append({'parser':'ordinary','class':type(error).__name__,'error':str(error)})
        try:
            parsed = selected.parse_header(raw)
            again,end = selected.parse_header_with_endpoint(raw)
            require(again == parsed, 'endpoint carrier changed selected result')
            output['selected'] = {'module':parsed.is_module,'prelude':parsed.prelude,
                                  'imports':[{'name':list(n.name),'exported':n.exported,'meta':n.meta,'all':n.all} for n in parsed.imports],
                                  'header_end_character':end,'header_end_byte':len(text[:end].encode())}
        except Exception as error:
            output['errors'].append({'parser':'selected','class':type(error).__name__,'error':str(error)})
        if not output['errors']:
            a,b = output['ordinary'],output['selected']
            names = [r['name'] for r in b['imports']]
            if not b['prelude']:
                require(b['imports'][:2] == [{'name':['Init'],'exported':True,'meta':False,'all':False},
                                            {'name':['Init'],'exported':True,'meta':True,'all':False}], 'unexpected selected implicit imports')
                names = names[:1]+names[2:]
            output['explicit_import_names'] = a['imports'] if b['prelude'] else a['imports'][1:]
            comparisons = {'module':a['module']==b['module'], 'ordered_import_names':a['imports']==names,
                           'header_endpoint_character':a['header_end_character']==b['header_end_character'],
                           'header_endpoint_byte':a['header_end_byte']==b['header_end_byte']}
            output['comparisons'] = comparisons
            output['coverage_passed'] = all(comparisons.values())
            if not output['coverage_passed']:
                output['errors'].append({'parser':'comparison','class':'Mismatch','error':'ordinary/selected parser results differ'})
            end = b['header_end_byte']
            output['header_bytes_sha256'] = digest(raw[:end])
            output['body_start_utf8_preview'] = text[b['header_end_character']:][:128]
    return output


def run():
    started = utc()
    capture_path=Path(__file__).resolve(strict=True)
    capture_sha256=digest(capture_path.read_bytes())
    capture_source=guarded_read(capture_path,capture_sha256)
    controls = {name:guarded_read(C/name,digest_) for name,digest_ in CONTROLS.items()}
    direction = strict_json(controls['native-challenge-scope-root-design-direction-v1.json'])
    require(direction['bounded_source_design_direction_cleared'] is True and direction['old_D_satisfied'] is False, 'wrong source direction')
    inventories = {key:strict_json(controls[f'evidence/native-staging-v1/{dirname}-source-inventory.json']) for key,dirname,_ in PROJECTS}
    sources = []
    for key,dirname,count in PROJECTS:
        inventory = inventories[key]
        names = sorted(p for p in inventory if p.endswith('.lean') or p == 'lakefile.toml')
        require(len(names)==count+1 and sum(p.endswith('.lean') for p in names)==count, 'wrong source membership')
        for name in names:
            require(not name.startswith('/') and all(p not in ('','.','..') for p in name.split('/')), 'unsafe inventory path')
            sources.append({'project':key,'source_root':'/workspace/upstream-'+dirname,'source_relative':name,
                            'source_sha256':inventory[name],'snapshot_relative':'sources/'+key+'/'+name})
    require(len(sources)==3209, 'wrong total source capture count')
    OUT.mkdir(exist_ok=False)
    save('capture-request.json', {'schema':'native_explicit_header_capture_request_v1','started_utc':started,
        'input_controls':CONTROLS,'source_membership':sources,'Lean_source_count':3207,'TOML_source_count':2,
        'capture_program':{'path':str(capture_path),'sha256':capture_sha256},
        'ordinary_plain_snapshots_only':True,'archive_or_compression':False,
        'installed_tool_or_build_inputs_selected':False,'proof_tools_or_lock':False,
        'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False})
    ordinary,selected,endpoint_source = parser_modules(controls)
    write_exclusive('selected-parser-endpoint-return-only.py',endpoint_source.encode())
    rows=[]; errors=[]; challenge_imports=[]; total=0
    first_observations={}; captured_identity={}
    for index,source in enumerate(sources):
        path=Path(source['source_root'])/source['source_relative']
        raw=guarded_read(path,source['source_sha256'],Path(source['source_root']))
        first_observations[str(path)]=PATHS[str(path)]
        copied=write_exclusive(source['snapshot_relative'],raw)
        captured_identity[source['snapshot_relative']]=identity(copied)
        row=dict(source,source_path=str(path),canonical_source_path=str(path.resolve(strict=True)),source_bytes=len(raw))
        if source['source_relative'].endswith('.lean'):
            row['header']=calculate(raw,ordinary,selected)
            if not row['header']['coverage_passed']:
                errors.append({'source':str(path),'source_sha256':source['source_sha256'],'snapshot_relative':source['snapshot_relative'],'errors':row['header']['errors']})
                if len(errors)==1:
                    print(json.dumps({'first_header_coverage_failure':errors[-1],'capture_continues_without_acceptance':True}),flush=True)
            for parser in ('ordinary','selected'):
                h=row['header'][parser]
                if h is not None:
                    imports=h['imports'] if parser=='ordinary' else [n['name'] for n in h['imports']]
                    if ['ConLeche','Challenge'] in imports:
                        challenge_imports.append({'source':str(path),'parser':parser,'source_sha256':source['source_sha256']})
        else:
            with no_operations(filesystem=True):
                config=tomllib.loads(raw.decode('utf-8'))
            row['TOML']={'name':config['name'],'defaultTargets':config['defaultTargets'],'parsed':True}
        rows.append(row);total+=len(raw)
        if (index+1)%500==0:
            print(json.dumps({'captured_sources':index+1,'header_failures':len(errors)}),flush=True)
    save('source-file-observations-before.json',first_observations)
    save('source-path-bindings-before.json',PATHS)
    save('header-census.json',{'schema':'native_explicit_complete_header_census_v1','rows':rows,
        'Lean_source_count':3207,'TOML_source_count':2,'unsupported_header_count':len(errors),
        'complete_supported_header_coverage':not errors,'literal_Challenge_imports':challenge_imports,
        'implicit_Init_meta_duplicate_kept_in_selected_flags':True,
        'body_or_dynamic_import_analysis':False,'actual_Lean_or_Lake_parser_execution':False,
        'proof_acceptance':False,'full_port_complete':False})
    save('unsupported-headers.json',{'schema':'native_explicit_header_diagnostics_v1','failures':errors,
        'fallback_used':False,'coverage_acceptance':not errors,'proof_acceptance':False,'full_port_complete':False})
    readback=[]
    for row in rows:
        path=OUT/row['snapshot_relative']
        require(identity(path)==captured_identity[row['snapshot_relative']], 'snapshot identity changed before readback')
        raw=path.read_bytes()
        require(len(raw)==row['source_bytes'] and digest(raw)==row['source_sha256'], 'snapshot readback differs')
        require(identity(path)==captured_identity[row['snapshot_relative']], 'snapshot identity changed during readback')
        readback.append({'snapshot_relative':row['snapshot_relative'],'sha256':digest(raw),'bytes':len(raw)})
    found={str(p.relative_to(OUT)) for p in (OUT/'sources').rglob('*') if p.is_file()}
    require(found=={row['snapshot_relative'] for row in rows}, 'snapshot set is not exact')
    require(not any(p.is_symlink() for p in (OUT/'sources').rglob('*')), 'snapshot tree contains alias')
    save('snapshot-readback.json',{'schema':'native_explicit_source_snapshot_readback_v1','file_count':len(readback),'total_bytes':total,'rows':readback,'all_bytes_and_leaf_identities_equal':True})
    for source in sources:
        path=Path(source['source_root'])/source['source_relative']
        guarded_read(path,source['source_sha256'],Path(source['source_root']))
    for name,expected in CONTROLS.items():
        guarded_read(C/name,expected)
    guarded_read(capture_path,capture_sha256)
    for path,before in list(PATHS.items()):
        require({'identity':identity(Path(path)),'resolved_path':str(Path(path).resolve(strict=True))}==before,'terminal alias identity changed: '+path)
    save('source-path-bindings-after.json',PATHS)
    require(not FORBIDDEN,'forbidden pure calculation operation attempted')
    workspace_summary={}
    for key,_,expected_count in PROJECTS:
        selected_rows=[row for row in rows if row['project']==key and 'header' in row]
        require(len(selected_rows)==expected_count,'lost workspace header row')
        workspace_summary[key]={
            'Lean_sources':len(selected_rows),
            'TOML_files':sum(row['project']==key and 'TOML' in row for row in rows),
            'source_bytes':sum(row['source_bytes'] for row in rows if row['project']==key),
            'ordinary_parser_success':sum(row['header']['ordinary'] is not None for row in selected_rows),
            'selected_parser_success':sum(row['header']['selected'] is not None for row in selected_rows),
            'complete_supported_crosscheck_success':sum(row['header']['coverage_passed'] for row in selected_rows),
            'unsupported_or_mismatched_headers':sum(not row['header']['coverage_passed'] for row in selected_rows),
            'selected_module_headers':sum(row['header']['selected'] is not None and row['header']['selected']['module'] for row in selected_rows),
            'selected_prelude_headers':sum(row['header']['selected'] is not None and row['header']['selected']['prelude'] for row in selected_rows),
            'selected_explicit_import_occurrences':sum(len(row['header'].get('explicit_import_names',[])) for row in selected_rows),
        }
    save('workspace-summary.json',{'schema':'native_explicit_header_workspace_summary_v1','workspaces':workspace_summary,
        'ordered_names_compared_after_only_the_known_implicit_Init_meta_duplicate_adjustment':True,
        'proof_acceptance':False,'full_port_complete':False})
    summary={'schema':'native_explicit_complete_header_capture_result_v1','status':'captured_and_supported_headers_crosschecked' if not errors else 'captured_but_header_coverage_refused',
        'started_utc':started,'finished_utc':utc(),'source_files':3209,'Lean_headers':3207,'TOML_files':2,'source_bytes':total,
        'project_Lean_counts':{key:count for key,_,count in PROJECTS},'source_controls_sha256':CONTROLS,
        'workspace_summary':workspace_summary,'capture_program_sha256':capture_sha256,
        'ordinary_parser_sha256':CONTROLS['native_helper_artifact_contract_v2.py'],'selected_parser_sha256':CONTROLS['native_helper_semantics_core_v2.py'],
        'selected_endpoint_instrumentation':'AST-only rename and final return Header->(Header,pos); public Header result compared on every successful header',
        'unsupported_headers':len(errors),'literal_Challenge_imports':challenge_imports,'complete_supported_header_coverage':not errors,
        'source_bytes_and_bound_path_identities_unchanged_before_after':True,'snapshot_full_readback_passed':True,
        'capture_scope':'Complete inventory-listed Lean and top-level lakefile.toml only, not the complete source checkout or current external package/tool registry.',
        'header_scope':'Pinned pure selected grammar/name/flag/endpoint observations; body/dynamic imports and actual installed Lean/Lake semantics remain outside this census.',
        'finite_observation_not_atomic':True,'archive_or_compression_job':False,'forbidden_operation_attempts':FORBIDDEN,
        'new_native_stage_or_worker':False,'tool_binaries_build_outputs_or_process_reads':False,'proof_tools_or_lock':False,
        'old_D_satisfied':False,'old_D_modified':False,'implementation_authorized':False,'execution_authorized':False,
        'proof_acceptance':False,'full_port_complete':False}
    save('result.json',summary)
    # Retain the exact capture program and inputs, not only their labels.
    write_exclusive('capture-source.py',capture_source)
    for name,raw in controls.items():write_exclusive('controls/'+name,raw)
    outputs={str(p.relative_to(OUT)):{'sha256':digest(p.read_bytes()),'bytes':p.stat().st_size} for p in sorted(OUT.rglob('*')) if p.is_file()}
    save('manifest.json',{'schema':'native_explicit_header_capture_manifest_v1','files':outputs,
        'result_sha256':outputs['result.json']['sha256'],'source_count':3209,'complete_header_coverage':not errors,
        'proof_acceptance':False,'full_port_complete':False})
    for p in sorted((p for p in OUT.rglob('*') if p.is_dir()),key=lambda p:len(p.parts),reverse=True):fsync_dir(p)
    fsync_dir(OUT)
    print(json.dumps({'status':summary['status'],'captured':3209,'Lean_headers':3207,'unsupported_headers':len(errors),
        'source_bytes':total,'result_sha256':digest((OUT/'result.json').read_bytes()),'manifest_sha256':digest((OUT/'manifest.json').read_bytes())}),flush=True)
    return 0 if not errors else 2


if __name__=='__main__':
    try:
        with no_operations():
            result=run()
    except BaseException:
        failure={'schema':'native_explicit_header_capture_failure_v1','recorded_utc':utc(),'exception':traceback.format_exc(),
                 'forbidden_operation_attempts':FORBIDDEN,'proof_acceptance':False,'full_port_complete':False,
                 'source_coverage_accepted':False,'actual_native_or_proof_job':False}
        if OUT.is_dir() and not (OUT/'capture-failure.json').exists():save('capture-failure.json',failure)
        print(json.dumps(failure),flush=True)
        raise
    raise SystemExit(result)
