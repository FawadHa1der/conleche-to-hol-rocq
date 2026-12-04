"""Independent repository-only descriptor/graph/configuration review.

Does not reread upstream sources or execute the investigation, Lean or Lake.
The full3207-header census remains author-reported; five retained Lean snapshots
can be reparsed independently here. This creates review evidence only.
"""
import ast
import gzip
import hashlib
import json
from pathlib import Path
import re
import tomllib

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud'
E=C/'evidence/native-challenge-scope-source-v1'
OUT=C/'evidence/native-challenge-scope-independent-source-v1'
CHECKED={}
def read(p,expected=None):
    p=Path(p);assert str(p).startswith(str(C)),'repository-only review'
    raw=p.read_bytes();digest=hashlib.sha256(raw).hexdigest()
    assert expected is None or digest==expected,str(p)
    CHECKED[str(p)]=digest;return raw
def js(p,expected=None):return json.loads(read(p,expected))
record=js(C/'native-challenge-scope-source-investigation-v1.json','f13051e486f1f868146bce2eedbf7277b82794234d19762c3a4d1374f7433181')
manifest=js(E/'manifest.json','83a09763fe068c26943c4116107bb60e9d62e2d68522013732100f172e4b0d02')
for path,row in manifest['files'].items():
    raw=read(ROOT/path,row['sha256']);assert len(raw)==row['bytes']
analysis=js(E/'analysis.json',record['analysis']['sha256'])
comparison=js(E/'cross-workspace-comparison.json')
catalog=read(C/'native_helper_artifact_contract_v2.py','18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133').decode()
design=js(C/'native-helper-build-worker-design-v1.json','561c369d9c4e6aa46448d769c934566678dafb3ed031178febd74bb8aa342d43')
inputs=analysis['checked_inputs'];assert len(inputs)==analysis['checked_input_count']==3217
inventories={key:js(C/f'evidence/native-staging-v1/{name}-source-inventory.json') for key,name in [('conleche','con-leche'),('conagua','con-agua')]}
for path,row in inputs.items():
    assert set(row)=={'sha256','bytes'} and re.fullmatch('[0-9a-f]{64}',row['sha256']) and type(row['bytes'])is int and row['bytes']>=0
    if path.startswith(str(C)):read(Path(path),row['sha256'])
configs={key:tomllib.loads(read(E/'sources'/key/'lakefile.toml').decode()) for key in ('conleche','conagua')}
def closure(graph,roots):
    local=set();external=set();pending=list(roots)
    while pending:
        module=pending.pop(0)
        if module in local or module in external:continue
        if module not in graph:external.add(module);continue
        local.add(module);pending.extend(graph[module]['imports'])
    visiting=set();visited=set()
    def visit(name):
        if name not in local or name in visited:return
        assert name not in visiting,'cycle in selected local graph'
        visiting.add(name)
        for imp in graph[name]['imports']:visit(imp)
        visiting.remove(name);visited.add(name)
    for name in local:visit(name)
    return local,external
def seeds(inv,lib):
    src=lib.get('srcDir','').strip('./');prefix=src+'/' if src else ''
    roots=lib.get('roots',[lib['name']]);globs=lib.get('globs',roots)
    names={p[len(prefix):-5].replace('/','.') for p in inv if p.startswith(prefix) and p.endswith('.lean')}
    found=set()
    for g in globs:
        if g.endswith('.+'):found|={n for n in names if n.startswith(g[:-1])}
        elif g.endswith('.*'):found|={n for n in names if n==g[:-2] or n.startswith(g[:-1])}
        else:assert g in names;found.add(g)
    return found
scopes={};total_header_descriptors=0
for key,dirname in [('conleche','con-leche'),('conagua','con-agua')]:
    inv=inventories[key];workspace=analysis['workspaces'][key];graph=workspace['module_graph'];config=configs[key]
    expected_sources={p for p in inv if p.endswith('.lean')}
    indexed={p.removeprefix('/workspace/upstream-'+dirname+'/'):r for p,r in inputs.items() if p.startswith('/workspace/upstream-'+dirname+'/')}
    assert {p for p in indexed if p.endswith('.lean')}==expected_sources
    assert len(expected_sources)==workspace['retained_lean_sources']==workspace['all_header_count']
    for p,row in indexed.items():assert inv[p]==row['sha256']
    total_header_descriptors+=len(expected_sources)
    for name,row in graph.items():
        assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",name)
        assert row['source'] in expected_sources and row['sha256']==inv[row['source']]
        assert all(isinstance(imp,str) and imp for imp in row['imports'])
    assert not any('ConLeche.Challenge' in row['imports'] for row in graph.values())
    assert workspace['all_literal_header_incoming_challenge_edges']==[]
    roots=[r for r in design['root_targets_from_frozen_transition_plan'] if r['project']==dirname]
    assert [(r['kind'],r['target']) for r in roots]==[(r['kind'],r['target']) for r in workspace['helper_targets']]
    union=set();boundaries=set()
    libraries={l['name']:l for l in config['lean_lib']};executables={l['name']:l for l in config.get('lean_exe',[])}
    for target,reported in zip(roots,workspace['helper_targets']):
        assert inv[target['source']]==target['sha256']
        if target['kind']=='library':target_roots=seeds(inv,libraries[target['target']])
        elif target['kind']=='executable':target_roots={executables[target['target']].get('root',target['target'])}
        else:target_roots={target['target']}
        assert target_roots==set(reported['roots'])
        local,external=closure(graph,target_roots)
        assert local==set(reported['modules']) and external==set(reported['unresolved_in_local_graph'])
        assert 'ConLeche.Challenge' not in local|external
        union|=local;boundaries|=external
    main,external=closure(graph,{'ConLeche.MainTheorem'})
    assert main==set(workspace['main_theorem_local_closure']['modules'])
    assert external==set(workspace['main_theorem_local_closure']['unresolved_in_local_graph'])
    assert 'ConLeche.Challenge' not in main|external
    assert union==set(workspace['helper_local_union'])
    projected={r['key'][1] for r in workspace['projected_helper_rows'] if r['key'][0]==key}
    assert union==projected
    for target in workspace['default_roots']:
        direct=seeds(inv,libraries[target['target']]) if target['kind']=='library' else {executables[target['target']].get('root',target['target'])}
        assert direct==set(target['roots'])
    scopes[key]={'lean_header_descriptors':len(expected_sources),'graph_rows':len(graph),'helper_targets':len(roots),'helper_local':len(union),'main_local':len(main),
                 'main_in_helper':main<=union,'helper_main_local_union':len(main|union),'helper_main_overlap':len(main&union),
                 'nonlocal_helper_imports':sorted(boundaries),'nonlocal_main_imports':sorted(external),
                 'actual_resolution_verified':False}
assert total_header_descriptors==3207
assert scopes['conleche']['helper_local']==560 and scopes['conagua']['helper_local']==425
assert scopes['conleche']['main_local']==535 and scopes['conagua']['main_local']==536
assert scopes['conagua']['helper_main_local_union']==916
vendored=configs['conagua'];lib=next(l for l in vendored['lean_lib'] if l['name']=='ConLeche')
assert lib['srcDir']=='vendor/con-leche' and lib['globs']==['ConLeche','ConLeche.+'] and 'ConLeche' in vendored['defaultTargets']
default=seeds(inventories['conagua'],lib);assert len(default)==564 and 'ConLeche.Challenge' in default
assert 'ConLecheChallenge' not in configs['conleche']['defaultTargets']

# Recheck exact retained source bytes and literal statement headers. This is
# not elaboration and does not read the unretained3202 upstream files.
snapshot_headers={};texts={}
for path in (E/'sources').rglob('*.lean'):
    raw=read(path);texts[str(path.relative_to(E/'sources'))]=raw.decode()
    key='conagua' if '/conagua/' in str(path) else 'conleche'
    original=str(path.relative_to(E/'sources'/key));assert hashlib.sha256(raw).hexdigest()==inventories[key][original]
    # The ordinary import statements in these five snapshots are all explicit
    # lines before the first section/doc/body command; use direct line census.
    names=re.findall(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.\']*)\s*$',raw.decode(),re.M)
    assert 'ConLeche.Challenge' not in names;snapshot_headers[str(path)]=names
assert len(texts)==5
for suffix in ('Challenge.lean','MainTheorem.lean'):
    assert texts['conleche/ConLeche/'+suffix]==texts['conagua/vendor/con-leche/ConLeche/'+suffix]
for comparison_row in analysis['source_signature_comparisons']:
    key=comparison_row['project'];prefix=key+('/vendor/con-leche' if key=='conagua' else '')+'/ConLeche/'
    name=comparison_row['name'].split('.')[-1];headers=[]
    for file in ('Challenge.lean','MainTheorem.lean'):
        s=texts[prefix+file];marker='theorem '+name+' ';assert s.count(marker)==1;start=s.index(marker);headers.append(s[start:s.index(':=',start)])
    assert headers[0]==headers[1]==comparison_row['challenge_header']==comparison_row['solution_header']
    assert hashlib.sha256(headers[0].encode()).hexdigest()==comparison_row['challenge_header_sha256']
old=analysis['workspaces']['conleche'];new=analysis['workspaces']['conagua']
a=set(old['main_theorem_local_closure']['modules']);b=set(new['main_theorem_local_closure']['modules'])
changed=[n for n in sorted(a&b) if old['module_graph'][n]['sha256']!=new['module_graph'][n]['sha256']]
assert changed==[row['module'] for row in record['dependency_context_comparison']['shared_main_modules_with_changed_source']]
assert b-a=={'ConLeche.Util.PtrEq'} and a-b==set()
projection_raw=gzip.decompress(read(C/'evidence/native-helper-setup-source-projection-v1/projection-attempt-v1.json.gz'))
assert hashlib.sha256(projection_raw).hexdigest()=='2cc11faef5a37caba9b0bbc4c32c8d41be451c451f0dd9cc3348334a76131559'
projection=json.loads(projection_raw)
for workspace in projection['workspaces']:
    key='conleche' if workspace['version']=='4.35.0' else 'conagua'
    rows=workspace['projected_setups'];reported=analysis['workspaces'][key]['projected_helper_rows']
    assert [(r['key'],r['source_sha256']) for r in rows]==[(r['key'],r['source_sha256']) for r in reported]
    assert not any(r['key'][1]=='ConLeche.Challenge' for r in rows)
nightly=next(w for w in projection['workspaces'] if w['version']!='4.35.0')
foreign=[r for r in nightly['projected_setups'] if r['key'][0]!='conagua'];assert len(foreign)==17
for path,digest in CHECKED.items():assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest
report={'schema':'native_challenge_independent_metadata_and_source_review_v1','checked_repository_files':CHECKED,'author_input_descriptor_count':3217,
        'inventory_matched_Lean_descriptors':3207,'Lean_byte_snapshots_independently_checked':5,'all3207_headers_independently_reparsed':False,
        'source_graph_traversal_independently_recomputed':True,'source_graphs':scopes,'vendored_default_ConLeche_glob_seeds':564,
        'literal_statement_headers_rechecked':4,'changed_dependency_names':changed,'extra_vendored_module':'ConLeche.Util.PtrEq',
        'historical_Kraken_projected_rows':17,'nightly_source_only_union_without_audit_or_tool_modules':933,
        'exact_runtime_artifact_closure_verified':False,'old_default_D_satisfied':False,'current_D_changed':False,
        'actual_native_or_proof_execution':False,'external_source_tool_build_runtime_reads':False,'implementation_authorized':False,
        'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with (OUT/'review-calculation.json').open('x')as out:json.dump(report,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({'repo_files':len(CHECKED),'descriptors':3217,'Lean_descriptors':3207,'Lean_snapshots':5,'local_scopes':scopes,'proof_acceptance':False},sort_keys=True))
