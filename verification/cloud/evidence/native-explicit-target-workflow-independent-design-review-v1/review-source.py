"""Independent repository-snapshot-only design review; no native tool execution.

This checker does not run the author's capture or assembly entry points. It
reconstructs the admitted literal headers, ownership and direct-import closures.
It is not Lean/Lake execution and does not construct an artifact registry.
"""
import contextlib
import dataclasses
import fcntl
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
import types
from unittest.mock import patch

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
CAP = C/'evidence/native-explicit-header-census-v1'
OUT = C/'evidence/native-explicit-target-workflow-independent-design-review-v1'
READS = {}

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def require(ok, why):
    if not ok:
        raise ValueError(why)

def read(path, expected=None):
    require(path.is_relative_to(C) and '..' not in path.parts, 'repository-only input')
    require(path.resolve(strict=True) == path, 'no lexical aliases')
    a = path.stat()
    require(stat.S_ISREG(a.st_mode) and a.st_nlink == 1, 'private regular input')
    raw = path.read_bytes()
    b = path.stat()
    fields = lambda s: (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    require(fields(a) == fields(b), 'input changed during read')
    sha = digest(raw)
    require(expected is None or sha == expected, 'digest mismatch: '+str(path))
    row = {'sha256':sha,'bytes':len(raw),'identity':list(fields(a))}
    require(str(path) not in READS or READS[str(path)] == row, 'input changed across reads')
    READS[str(path)] = row
    return raw

def strict(raw):
    def pairs(xs):
        d = {}
        for k,v in xs:
            require(k not in d, 'duplicate JSON key')
            d[k] = v
        return d
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda s: (_ for _ in ()).throw(ValueError(s)))

def source_header(raw):
    """Separately written token cursor for the admitted literal header subset."""
    text = raw.decode('utf-8')
    require(not text.startswith('\ufeff'), 'BOM')
    i = 0
    def skip():
        nonlocal i
        while i < len(text):
            if text[i] in ' \r\n':
                i += 1
            elif text.startswith('--', i):
                nl = text.find('\n', i)
                i = len(text) if nl < 0 else nl+1
            elif text.startswith('/-', i) and not text.startswith(('/--','/-!'),i):
                require(not text.startswith('/-/',i), 'ambiguous comment opener')
                i += 2
                depth = 1
                while depth:
                    require(i < len(text), 'unclosed comment')
                    token = text[i:i+2]
                    if token == '/-':
                        depth += 1; i += 2
                    elif token == '-/':
                        depth -= 1; i += 2
                    else:
                        i += 1
            else:
                require(not text[i].isspace(), 'unsupported whitespace')
                break
    def keyword(value):
        nonlocal i
        if not text.startswith(value, i):
            return False
        end = i+len(value)
        require(end == len(text) or not (text[end].isalnum() or text[end] in "_'"), 'keyword prefix')
        i = end
        skip()
        return True
    skip()
    module = keyword('module')
    prelude = keyword('prelude')
    imports = []
    if not prelude:
        imports = [dict(name=['Init'],exported=True,meta=m,all=False) for m in [False,True]]
    while True:
        start = i
        public = keyword('public')
        meta = keyword('meta')
        if not keyword('import'):
            i = start
            break
        all_ = keyword('all')
        match = re.match(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", text[i:])
        require(match is not None, 'literal ASCII Name required')
        name = match.group()
        i += len(name)
        require(i == len(text) or text[i].isspace() or text.startswith(('--','/-'),i), 'trailing import syntax')
        require(module or not (public or meta or all_), 'modifier without module')
        require(not (public and all_), 'public all')
        imports.append(dict(name=name.split('.'),exported=public or not module,meta=meta,all=all_))
        skip()
    return dict(module=module,prelude=prelude,imports=imports,
                header_end_character=i,header_end_byte=len(text[:i].encode()))

def parse_graph(config, sources, headers):
    graph = {}
    def matches(glob, name):
        if glob.endswith('.*'):
            return name == glob[:-2] or name.startswith(glob[:-2]+'.')
        if glob.endswith('.+'):
            return name.startswith(glob[:-2]+'.')
        return name == glob
    for path, raw in sources.items():
        for lib in config['lean_lib']:
            prefix = lib.get('srcDir','').removeprefix('./')
            prefix = '' if prefix in ('','.') else prefix+'/'
            if not path.startswith(prefix):
                continue
            name = path[len(prefix):-5].replace('/','.')
            roots = lib.get('roots',[lib['name']])
            globs = lib.get('globs',roots)
            owned = any(matches(g,name) for g in globs)
            owned |= any((name == root or name.startswith(root+'.')) and any(matches(g,root) for g in globs) for root in roots)
            if owned:
                graph[name] = dict(source=path,sha256=digest(raw),library=lib['name'],
                                   imports=['.'.join(x['name']) for x in ordinary_imports(headers[path])])
    return graph

def ordinary_imports(header):
    xs = header['imports']
    return xs if header['prelude'] else xs[:1]+xs[2:]

def closure(graph, roots):
    seen, external, todo = set(),set(),list(roots)
    while todo:
        name = todo.pop()
        if name not in graph:
            external.add(name)
        elif name not in seen:
            seen.add(name)
            todo.extend(graph[name]['imports'])
    return sorted(seen), sorted(external)

def manifest(base):
    m = strict(read(base/'manifest.json'))
    for name,row in m['files'].items():
        require(not name.startswith('/') and '..' not in Path(name).parts, 'manifest path')
        require(len(read(base/name,row['sha256'])) == row['bytes'], 'manifest size')
    actual = {str(p.relative_to(base)) for p in base.rglob('*') if p.is_file()}
    require(actual == set(m['files'])|{'manifest.json'}, 'manifest membership')
    require(not any(p.is_symlink() for p in base.rglob('*')), 'manifest alias')
    return len(m['files'])

def run():
    read(Path(__file__).resolve())
    design = strict(read(C/'native-explicit-target-workflow-design-v1.json','df26a4aaaacf3660f2f39cd2fa1edf5d2992b304f7ab504c09214b659e78853e'))
    read(C/design['document'],design['document_sha256'])
    for field in ['repository_input_pins','additional_document_pins']:
        for name, sha in design[field].items():
            read(C/name,sha)
    counts = {'census_manifest_members':manifest(CAP),
              'design_manifest_members':manifest(C/'evidence/native-explicit-target-workflow-design-v1')}
    retained = strict(read(C/'evidence/native-explicit-target-workflow-design-v1/checked-repository-inputs.json'))
    for name, row in retained.items():
        require(len(read(Path(name),row['sha256'])) == row['bytes'], 'retained pin size')
    counts['author_retained_input_rows'] = len(retained)
    census = strict(read(CAP/'header-census.json'))
    ledger = strict(read(C/design['source_scope_ledger']['path'],design['source_scope_ledger']['sha256']))
    analysis = strict(read(C/'evidence/native-challenge-scope-source-v1/analysis.json'))
    old = strict(read(C/'native-helper-build-worker-design-v1.json'))
    source_rows = {(r['project'],r['source_relative']):r for r in census['rows']}
    require(len(source_rows) == len(census['rows']) == 3209, 'census cardinality')
    header_counts = {}
    graphs = {}
    for workspace, dirname in [('conleche','con-leche'),('conagua','con-agua')]:
        inventory = strict(read(C/f'evidence/native-staging-v1/{dirname}-source-inventory.json'))
        expected = {n for n in inventory if n.endswith('.lean') or n == 'lakefile.toml'}
        require({n for w,n in source_rows if w == workspace} == expected, 'inventory selection')
        config = tomllib.loads(read(CAP/source_rows[workspace,'lakefile.toml']['snapshot_relative'],inventory['lakefile.toml']).decode())
        sources, headers = {}, {}
        tally = dict(Lean=0,bytes=0,module=0,prelude=0,explicit_import_occurrences=0,literal_Challenge_imports=0)
        for name in sorted(expected):
            row = source_rows[workspace,name]
            require(row['snapshot_relative'] == f'sources/{workspace}/{name}', 'snapshot addressing')
            raw = read(CAP/row['snapshot_relative'],inventory[name])
            require(row['source_sha256'] == digest(raw) and row['source_bytes'] == len(raw), 'source row')
            tally['bytes'] += len(raw)
            if name == 'lakefile.toml':
                continue
            h = source_header(raw)
            require(h == row['header']['selected'], 'independent header mismatch: '+name)
            ordinary = dict(module=h['module'],imports=[x['name'] for x in ordinary_imports(h)],
                            header_end_character=h['header_end_character'],header_end_byte=h['header_end_byte'])
            require(ordinary == row['header']['ordinary'], 'ordinary header mismatch')
            require(digest(raw[:h['header_end_byte']]) == row['header']['header_bytes_sha256'], 'header bytes')
            require(row['header']['coverage_passed'] and not row['header']['errors'], 'header coverage')
            explicit = h['imports'] if h['prelude'] else h['imports'][2:]
            require([x['name'] for x in explicit] == row['header']['explicit_import_names'], 'literal import names')
            tally['Lean'] += 1
            tally['module'] += h['module']; tally['prelude'] += h['prelude']
            tally['explicit_import_occurrences'] += len(explicit)
            tally['literal_Challenge_imports'] += sum(x['name'] == ['ConLeche','Challenge'] for x in explicit)
            sources[name], headers[name] = raw,h
        graph = parse_graph(config,sources,headers)
        helper = set()
        for target in analysis['workspaces'][workspace]['helper_targets']:
            if target['kind'] == 'executable':
                exe = next(x for x in config['lean_exe'] if x['name'] == target['target'])
                require(target['roots'] == [exe['root']], 'executable root')
                for name in target['roots']:
                    if name not in graph:
                        path = name.replace('.','/')+'.lean'
                        graph[name] = dict(source=path,sha256=digest(sources[path]),library=None,
                                           imports=['.'.join(x['name']) for x in ordinary_imports(headers[path])])
            names,external = closure(graph,target['roots'])
            require(names == target['modules'] and external == target['unresolved_in_local_graph'],'helper closure')
            helper.update(names)
        require(graph == analysis['workspaces'][workspace]['module_graph'],'independent ownership graph')
        main, _ = closure(graph,['ConLeche.MainTheorem'])
        union = sorted(helper|set(main))
        expected_rows = []
        for name in union:
            g = graph[name]; row = source_rows[workspace,g['source']]
            expected_rows.append(dict(module=name,**g,snapshot_relative=row['snapshot_relative'],
                header_bytes_sha256=row['header']['header_bytes_sha256'],flagged_imports=headers[g['source']]['imports'],
                in_helper_closure=name in helper,in_MainTheorem_closure=name in main))
        saved = ledger['workspaces'][workspace]
        require(expected_rows == saved['rows'], 'complete ledger rows')
        require(saved['unresolved_project_external_names'] == sorted({n for k in union for n in graph[k]['imports'] if n not in graph}), 'external names')
        require('ConLeche.Challenge' not in union, 'Challenge in chosen direct closure')
        sizes = dict(helper_modules=len(helper),main_modules=len(main),intersection=len(helper&set(main)),project_source_union=len(union))
        for k,v in sizes.items():
            require(saved[k] == v, 'closure count')
        tally.update(sizes)
        tally['default_targets_preserved_in_snapshot'] = config['defaultTargets']
        header_counts[workspace] = tally
        graphs[workspace] = graph
    require(sum(x['bytes'] for x in header_counts.values()) == 60307599, 'source byte count')
    require(sum(x['Lean'] for x in header_counts.values()) == 3207, 'header count')
    require(design['nightly_ordered_cli_target_vector'] == old['phase_command_templates_not_launchable'][2]['target_names']+['ConLeche.MainTheorem'], 'nightly ordered vector')
    require(design['standalone_ordered_cli_target_vector'] == ['ConLecheTests'],'standalone vector')
    require(design['target_source_rows_not_execution_order'][:-1] == old['root_targets_from_frozen_transition_plan'], 'original target metadata preserved')
    for row in design['target_source_rows_not_execution_order']:
        key = 'conagua' if row['project'] == 'con-agua' else 'conleche'
        saved = source_rows[key,row['source']]
        require(saved['source_sha256'] == row['sha256'] and saved['source_bytes'] == row['bytes'], 'target source pin')
    main_sources = [source_rows['conleche','ConLeche/MainTheorem.lean'],source_rows['conagua','vendor/con-leche/ConLeche/MainTheorem.lean']]
    require({r['source_sha256'] for r in main_sources} == {design['statement_source_sha256']}, 'same Main source hash')
    require(all(value is None for value in design['actual_bindings'].values()), 'invented actual binding')
    for k in ['old_D_satisfied','old_D_modified','failed_default_reclassified','failed_artifact_reuse','implementation_authorized','execution_authorized','proof_acceptance','runtime_acceptance','full_port_complete','resource_approved','worker_stager_probe_implemented','full_goal_correspondence_replacement','compiler_ABI_ISA_correspondence']:
        require(design[k] is False,'scope flag '+k)
    require(design['logical_expected_axioms_per_original_and_typed_alias'] == ['propext','Classical.choice','Quot.sound'], 'axiom requirements')
    kraken = [r for r in analysis['workspaces']['conagua']['projected_helper_rows'] if r['key'][0] == 'kraken']
    require(ledger['historical_Kraken_projection_rows_not_recaptured'] == kraken and len(kraken) == 17, 'historical Kraken-only boundary')
    require(ledger['new_artifact_registry'] is None, 'invented registry')
    negatives = [b'\xef\xbb\xbfimport A',b'import A.*',b'import \xc2\xabA\xc2\xbb',b'\timport A',b'\xc2\xa0import A',b'/- missing',b'/-/ ambiguous -/ import A',b'public import A',b'module public import all A',b'imported A',b'module meta import A.1',b'import A; import B']
    for raw in negatives:
        try:
            source_header(raw)
        except (ValueError,UnicodeError):
            pass
        else:
            raise ValueError('negative fixture accepted: '+repr(raw))
    for raw in [b'module public import A\npublic section',b'/- outer /- inner -/ -/ module prelude\nmeta import all A\n/-! doc -/',b'import A\n-- line\nimport B\nnamespace X']:
        require(source_header(raw)['header_end_byte'] < len(raw), 'fixture body boundary')
    # Finite before/after retained-source evidence, not a runtime isolation claim.
    for path,row in list(READS.items()):
        read(Path(path),row['sha256'])
    result = dict(schema='native_explicit_target_workflow_independent_source_checks_v1',counts=counts,
        header_and_closure_counts=header_counts,independent_header_method='separately written admitted-subset token cursor; exact full selected flags, ordinary names/endpoints and raw header hashes',
        independent_ownership_method='source-by-source TOML ownership with later matching library overriding earlier; independent iterative import traversal',
        negative_header_fixtures=len(negatives),positive_header_fixtures=3,
        all_retained_inputs_unchanged=True,checked_input_count=len(READS),checked_inputs=READS,
        actual_Lean_or_Lake_parser_executed=False,body_dynamic_or_installed_closure_claimed=False,
        native_tool_process_archive_or_prefix_read=False,new_artifact_registry_constructed=False,
        proof_acceptance=False,runtime_acceptance=False,implementation_authorized=False,execution_authorized=False,full_port_complete=False)
    OUT.mkdir(exist_ok=False)
    (OUT/'checks.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps(dict(counts=counts,headers=header_counts,checked_inputs=len(READS),checks_sha256=digest((OUT/'checks.json').read_bytes())),indent=2))

if __name__ == '__main__':
    run()
