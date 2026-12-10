#!/usr/bin/env python3
"""Independent finite retained-source review; never imports a driver or tool."""
import copy,hashlib,json,os,re,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';L=R/'verification/logs'
D=C/'evidence/hol-dynamic-stage2-linux-source-design-v1'
OUT=C/'evidence/hol-dynamic-stage2-linux-independent-design-v1';OUT.mkdir(exist_ok=False)
FLAGS={'implementation_authorized':False,'launch_authorized':False,'actual_tool_artifact_process_archive_or_lock_read':False,
 'compiler_or_HOL_executed':False,'proof_acceptance':False,'full_port_complete':False}
blocked=[];checked={}
def guard(event,args):
    if event in ('open','os.listdir','os.scandir')and isinstance(args[0],(str,bytes,os.PathLike)):
        p=Path(os.fsdecode(args[0]))
        if not p.is_absolute()or not p.is_relative_to(R)or p.suffix not in ('.py','.json','.ml','.md'):
            blocked.append((event,str(p)));raise RuntimeError('repository source/metadata only')
    if event.startswith(('subprocess.','socket.','fcntl.'))or event in ('os.system','os.fork','os.exec','os.posix_spawn','os.kill','os.killpg'):
        blocked.append((event,'blocked'));raise RuntimeError('actual process/tool/lock forbidden')
sys.addaudithook(guard)
def identity(s):return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def read(path,expected=None):
    p=Path(path);p=p if p.is_absolute()else R/p
    assert p.is_relative_to(R)and p.suffix in ('.json','.py','.ml','.md')and p.resolve()==p
    before=p.stat();data=p.read_bytes();after=p.stat();assert identity(before)==identity(after)
    assert stat.S_ISREG(before.st_mode)and before.st_nlink==1
    row={'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data),'identity':identity(before)}
    if expected is not None:assert row['sha256']==expected['sha256']and row['bytes']==expected['bytes'],str(p)
    checked[str(p)]=row;return data
def obj(path):return json.loads(read(path))
def save(name,value):
    with(OUT/name).open('x')as f:json.dump(value,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
design=obj(C/'hol-dynamic-stage2-linux-source-design-v1.json')
assert checked[str(C/'hol-dynamic-stage2-linux-source-design-v1.json')]['sha256']=='9d96dbb44cb586a85efa2cf4d06dd1a60abaf807d8f0350d489ab57b1fd496c7'
manifest=obj(D/'manifest.json');assert checked[str(D/'manifest.json')]['sha256']=='5d469820d1ac32883ce7a5f55d1342338cca9da7d7c9995772bdec957eabc8e8'
for path,row in manifest['files'].items():read(path,row)
pins=obj(D/'freeze-input-pins.json');assert len(pins)==manifest['frozen_input_count']==492
for path,row in pins.items():
    read(path,row);assert checked[path]['identity']==row['identity'],path
inv=obj(D/'inventory.json');sup=obj(D/'dependency-and-export-supplement.json');contract=obj(D/'exact-audit-contract.json');audit=obj(D/'source-audit.json')
proof=obj(L/'hol-native-dynamic-restore-stage2-proof-proposal-v4.json');build=obj(L/'hol-native-dynamic-restore-stage2-build-proposal-v8.json')
project=obj(C/'hol-project-reconstruction-manifest-v1.json');hundred=obj(C/'remaining100-contract-v1.json')
accepted=obj(C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/selected-static32-result.json')
facts=inv['all373_source_facts'];names=set(facts);targets=sup['stage2_order'];full=sup['source_order'];rank={n:i for i,n in enumerate(full)}
assert len(names)==len(full)==len(rank)==373 and len(targets)==31
assert len(inv['base242'])==242 and len(inv['conditional100'])==100
assert set(inv['base242']).isdisjoint(inv['conditional100'])
assert full==inv['base242']+inv['conditional100']+targets
assert len(build['accepted_baseline']['unit_names'])==446
assert set(build['accepted_baseline']['unit_names'])&names==set(full[:342])
assert set(targets).isdisjoint(inv['conditional100'])and set(x['unit']for x in inv['stage3_sources']).isdisjoint(inv['conditional100'])
project_rows={x['unit']:x for x in project['sources']};assert set(project_rows)==names
hundred_rows={x['unit']:x for x in hundred['sources']};assert set(hundred_rows)==set(inv['conditional100'])
def mask_ml(text):
    out=list(text);i=0;depth=0;quote=None
    while i<len(text):
        if quote:
            if text[i]=='\\'and quote=='"':out[i:i+2]='  ';i+=2;continue
            if text[i]==quote:quote=None
            out[i]='\n'if text[i]=='\n'else' ';i+=1;continue
        if text.startswith('(*',i):depth+=1;out[i:i+2]='  ';i+=2;continue
        if text.startswith('*)',i):assert depth;depth-=1;out[i:i+2]='  ';i+=2;continue
        if depth:
            out[i]='\n'if text[i]=='\n'else' ';i+=1;continue
        if text[i]in ('"','`'):quote=text[i];out[i]=' ';i+=1;continue
        i+=1
    assert depth==0 and quote is None
    return ''.join(out)
alltext={}
for name,row in facts.items():
    assert row['sha256']==project_rows[name]['sha256']and row['source']==project_rows[name]['source']
    data=read(row['source'],row);text=data.decode();alltext[name]=text;masked=mask_ml(text)
    assert re.findall(r'(?m)^\s*open\s+([A-Z][A-Za-z_0-9]*)\s*;;',masked)==row['source_open_order']
    assert sorted(set(re.findall(r'\b([A-Z][A-Za-z_0-9]*)\.',masked)))==row['qualified_module_references']
    if name in inv['base242']:assert accepted['inputs'][str(R/row['source'])]==row['sha256']
    if name in hundred_rows:assert hundred_rows[name]['source_sha256']==row['sha256']

assert [x['unit']for x in design['ordered_loads']]==contract['exact_load_order']==proof['load_units']
assert len(set(proof['load_units']))==35
original={x['unit']:x for x in proof['pending_prerequisite_outputs']+proof['pending_controls']}
for index,row in enumerate(design['ordered_loads'],1):
    assert row['order']==index and row['sha256']==original[row['unit']]['source_sha256']
    read(row['source'],row)
    assert row['actual_fresh_Linux_CMI_sha256']is None and row['actual_fresh_Linux_CMO_sha256']is None
    process=row['unit']in sup['two_process_control_templates_require_Linux_successors']
    assert(row['future_Linux_source_sha256']is None)if process else row['future_Linux_source_sha256']==row['sha256']
assert len(sup['original33_sources_can_remain_byte_identical'])==33 and len(sup['two_process_control_templates_require_Linux_successors'])==2
assert sum(x['bytes']for x in design['ordered_loads'])==191772

# Reconstruct graph from source names, exact corrected command opens and retained
# initializer metadata. No historical artifact is opened.
records={x['unit']:x for x in build['source_cohort']['records']};commands={x['unit']:x['command']for x in build['new_sources']}
stage2={};direct=set()
for name in targets:
    row=facts[name];cmd=commands[name];opens=[cmd[i+1]for i,x in enumerate(cmd[:-1])if x=='-open']
    deps=set(records[name]['dependencies'])|set(opens)|set(row['source_open_order'])|set(row['qualified_module_references'])
    stage2[name]=deps;direct|=deps&set(full[:342])
    expected=next(r for r in inv['stage2_dependency_records']if r['unit']==name)
    assert expected['historical_ordered_command_opens']==opens and expected['project_dependencies']==sorted(deps&names)
    assert expected['external_provider_names']==sorted(deps-names)
assert sorted(direct)==inv['direct_prior_project_requirements']==sup['direct_prior_project_requirements']and len(direct)==39
graph={};sourcegraph={};external={};local=[]
for name,row in facts.items():
    lexical=set(row['source_open_order'])|set(row['qualified_module_references'])
    if 'Checker'in lexical:
        assert name in ('Eq_install','Nat_install','Quot_install','Zero_install')
        assert 'module Make (Checker : sig val facts : (string * thm) list end) = struct'in alltext[name]
        assert 'let fact s = List.assoc s Checker.facts;;'in alltext[name]
        lexical.remove('Checker');local.append(name)
    historical=set((project_rows[name]['historical_runtime_descriptor']or{}).get('required_initializers',[]))
    combined=lexical|historical|stage2.get(name,set());graph[name]=combined&names;external[name]=combined-names
    sourcegraph[name]=(lexical|set(records[name]['dependencies'])if name in records else lexical)&names
    supplied=sup['source_graph'][name]
    assert supplied['union_project_dependencies']==sorted(graph[name])and supplied['external_name_candidates']==sorted(external[name])
    assert all(rank[dep]<rank[name]for dep in graph[name])
def closure(edges,seeds):
    seen=set(seeds);todo=list(seeds)
    while todo:
        name=todo.pop()
        for dep in edges[name]:
            if dep not in seen:seen.add(dep);todo.append(dep)
    return seen
ancestors=closure(graph,targets);sourceanc=closure(sourcegraph,targets)
assert len(ancestors)==152 and len(sourceanc)==151
assert ancestors-sourceanc=={'Set_theory_quotient'}
assert [n for n in full if n in ancestors]==sup['combined_ancestor_order']
assert [n for n in inv['conditional100']if n in ancestors]==design['scope']['conditional100_ancestors']==sup['conditional100_ancestors']
assert len(ancestors-set(targets))==121 and len(sup['conditional100_ancestors'])==7
assert set.union(*(external[n]for n in ancestors))==set(sup['external_provider_candidates'])
assert len(local)==4

audsrc=read(L/'hol-native-dynamic-restore-stage2-export-audit-v1.ml').decode()
flat=[]
for array in sup['export_arrays']:
    name=array['unit'];text=alltext[name]
    match=re.search(r'let\s+'+re.escape(array['array'])+r'\s*=\s*\[(.*?)\]\s*;;',text,re.S);assert match
    pairs=re.findall(r'"([A-Za-z_0-9]+)"\s*,\s*([A-Za-z_0-9]+)',match[1])
    assert all(a==b for a,b in pairs)and[a for a,b in pairs]==array['ordered_names']
    flat.extend(name+'.'+a for a,b in pairs)
assert flat==sup['ordered146_export_names']==proof['expected_exports']and len(flat)==len(set(flat))==146
body=audsrc.split('let expected_exports = [',1)[1].split('let actual_exports =',1)[0]
quotes=[(n,json.loads(q))for n,q in re.findall(r'\("([^"]+)",\s*("(?:\\.|[^"\\])*")\)',body)]
assert quotes==[(x['name'],x['quotation'])for x in contract['exact_export_quotations']]
actual=audsrc.split('let actual_exports = List.concat [',1)[1].split('let declaration_expected =',1)[0]
refs=re.findall(r'List\.map \(fun \(n,th\) -> "([A-Za-z_0-9]+)\." \^ n,th\) ([A-Za-z_0-9]+)\.([A-Za-z_0-9]+)',actual)
assert refs==[(x['unit'],x['unit'],x['array'])for x in sup['export_arrays']]
declbody=audsrc.split('let declaration_expected = [',1)[1].split('let registration_witnesses =',1)[0]
declarations=re.findall(r'\("([^"]+)",\s*(true|false),\s*("(?:\\.|[^"\\])*"),\s*([A-Za-z_0-9.]+)\)',declbody)
expected_decl=[(x['unit']+'.'+x['name'],'true'if x['expected_term_operation']=='universal_close_free_variables'else'false',x['quotation'],x['unit']+'.'+x['name'])for x in contract['exact_declaration_quotations']]
assert [(n,b,json.loads(q),v)for n,b,q,v in declarations]==expected_decl and len(declarations)==37
witnessbody=audsrc.split('let registration_witnesses = [',1)[1].split('let encode =',1)[0]
witnesses=re.findall(r'\("([^"]+)",\s*([A-Za-z_0-9.]+)\)',witnessbody)
assert [n for n,v in witnesses]==contract['registration_witnesses']==proof['expected_registration_witnesses']and all(n==v for n,v in witnesses)and len(witnesses)==46
for row in contract['exact_export_quotations']+contract['exact_declaration_quotations']:
    assert row['quotation']in alltext[row['unit']]
    if 'quotation_sha256'in row:assert hashlib.sha256(row['quotation'].encode()).hexdigest()==row['quotation_sha256']
assert len(audit['checks'])==17 and all(v is True for v in audit['checks'].values())and len(audit['source_anchors'])==16
for span in audit['source_anchors']:
    text=read(span['source']).decode();assert hashlib.sha256(text.encode()).hexdigest()==span['source_sha256']
    assert span['exact_marker']in text.splitlines()[span['line']-1]
assert contract['expected_new_types']==[{'name':n,'arity':0}for n in ['source_mode_memos','source_cached_state','source_major_branch']]
assert len(contract['protocol_labels'])==13
for group in ['historical_signature_only32','stage3_sources','later13_targets']:
    for row in inv[group]:
        payload=read(row['source']);assert hashlib.sha256(payload).hexdigest()==row['sha256']
assert [len(inv[k])for k in ['historical_signature_only32','stage3_sources','later13_targets']]==[32,32,13]

def unknowns(record):
    origin=record['conditional_required_origin'];assert origin['mathematical_prefix']==342
    for key in ['accepted_result','independent_acceptance','root_acceptance','actual_definition_delta','full_state_terms_receipt','actual_registry','actual_object_provider_map']:assert origin[key]is None
    assert record['accepted_Linux_mathematical_prefix']==242
    for key in ['source','source_sha256','expected_baseline_registry']:assert record['bootstrap'][key]is None
    for key in ['fresh_signature_closure','fresh_provider_closure']:assert record['fresh_signature_policy'][key]is None
    for key in ['actual_definition_delta','actual_constant_delta']:assert record['scope'][key]is None
    for row in record['ordered_loads']:assert row['actual_fresh_Linux_CMI_sha256']is None and row['actual_fresh_Linux_CMO_sha256']is None
    assert record['proposed_resource_policy_not_authorization']['actual_host_cgroup_disk_observations']is None
    for key in ['implementation_authorized','launch_authorized','ready','driver_implemented','proof_acceptance','full_port_complete']:assert record[key]is False
unknowns(design)
assert contract['Linux_prestate_counts']is None and contract['Linux_prestate_terms_receipt']is None
assert all(sup[k]is None for k in ['HOL100_acceptance_anchor','actual_Linux_provider_closure','actual_Linux_signature_closure'])
assert all(row['actual_path']is None and row['actual_sha256']is None for row in design['stage3']['missing_original_interfaces'])
assert design['bootstrap']['current_provider_byte_authentication']is False
assert all(not design['fresh_signature_policy'][key]for key in ['historical_CMI_CMO_reuse_allowed','historical_declared_signature_CRC_target_allowed','signature_stubs_or_CRC_patches_allowed','new_extra_initializers_allowed'])
link=[row for row in obj(C/'remaining100-linux-plan-v3.json')['recipe']if row['label']=='link'];assert len(link)==1
assert[x for x in link[0]['command']if x.endswith('.cma')]==['unix.cma','zarith.cma']
frame=obj(C/'hol-remaining100-toolchain-frame-v1.json')
for name,row in design['bootstrap']['metadata_only_provider_rows'].items():assert frame['files'][name]==row

# Discriminating pure mutations of the review's finite contracts, not a Linux
# driver or a replacement theorem parser.
tests=[]
def reject(label,fn):
    try:fn()
    except (AssertionError,ValueError,KeyError):tests.append({'case':label,'rejected':True});return
    raise AssertionError('mutation accepted '+label)
def equal(a,b):assert a==b
tests.append({'case':'exact-original-finite-design-invariants','accepted':True})
for key in ['accepted_result','independent_acceptance','root_acceptance','actual_registry','actual_object_provider_map','full_state_terms_receipt','actual_definition_delta']:
    changed=copy.deepcopy(design);changed['conditional_required_origin'][key]='invented'
    reject('invented-future-'+key,lambda changed=changed:unknowns(changed))
changed=copy.deepcopy(design);changed['accepted_Linux_mathematical_prefix']=342
reject('promoting-conditional342-without-acceptance',lambda:unknowns(changed))
changed=copy.deepcopy(design);changed['bootstrap']['expected_baseline_registry']=446
reject('Mac446-substituted-for-unobserved-R0',lambda:unknowns(changed))
changed=copy.deepcopy(design);changed['ordered_loads'][0]['actual_fresh_Linux_CMO_sha256']='invented'
reject('invented-fresh-object',lambda:unknowns(changed))
reject('same-export-count-wrong-order',lambda:equal(flat,list(reversed(flat))))
reject('same-export-name-wrong-quotation',lambda:equal(quotes,[(quotes[0][0],'different'),*quotes[1:]]))
reject('declaration-closure-rule-flipped',lambda:equal(expected_decl,[(expected_decl[0][0],'false',*expected_decl[0][2:]),*expected_decl[1:]]))
reject('same-witness-count-substitution',lambda:equal(contract['registration_witnesses'],['other',*contract['registration_witnesses'][1:]]))
reject('missing-historical-union-ancestor',lambda:equal(ancestors,sourceanc))
reject('source-count-used-as-registry-cardinality',lambda:equal(len(build['accepted_baseline']['unit_names']),342))
reject('whole-registry-used-as-project-source-set',lambda:equal(set(build['accepted_baseline']['unit_names']),set(full[:342])))
for malformed in ['(* unterminated','"unterminated','`unterminated','*)']:
    reject('malformed-source-mask-'+malformed,lambda malformed=malformed:mask_ml(malformed))
assert not blocked
save('finite-independent-checks.json',{'schema':'hol_dynamic_stage2_independent_finite_design_checks_v1',
 'frozen_input_pins':492,'rechecked_author_finite_checks':17,'rechecked_source_spans':16,
 'load_count':35,'mathematical_sources':31,'unchanged_audit_controls':2,'platform_successors_required':2,
 'ordered_exports':146,'declaration_pairs':37,'registration_witnesses':46,'protocol_labels':13,
 'project_sources':373,'historical_registry_size':446,'historical_registry_project_intersection':342,
 'accepted_Linux_prefix':242,'conditional_prefix':342,'source_ancestors':151,'union_ancestors':152,
 'historical_additional_ancestor':['Set_theory_quotient'],'direct_prior_project_requirements':39,
 'conditional100_ancestors':sup['conditional100_ancestors'],'finite_checks':tests,
 'positive':sum(row.get('accepted',False)for row in tests),'negative':sum(row.get('rejected',False)for row in tests),
 'all_future_actual_anchors_remain_null':True,'prohibited_access_attempts':blocked,**FLAGS})
save('checked-inputs.json',checked)
print(json.dumps({'checked_inputs':len(checked),'pins':492,'source_spans':16,'loads':35,'exports':146,'declarations':37,'witnesses':46,
 'ancestors':152,'positive':sum(row.get('accepted',False)for row in tests),'negative':sum(row.get('rejected',False)for row in tests),'blocked':blocked}))
