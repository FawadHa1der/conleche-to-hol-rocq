"""Independent source/owned-fixture checks; no target main, provider or payload I/O."""
import ast
import copy
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

R=Path('/workspace/conleche-to-hol-rocq'); E=R/'verification/cloud/evidence'
H=Path(__file__).parent; T=E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1'
checks=[]; checked={}
def check(label, value):
    if not value: raise AssertionError(label)
    checks.append(label)
def reject(label, callback):
    try: callback()
    except (ValueError,KeyError,TypeError,AssertionError): checks.append(label)
    else: raise AssertionError('unexpected acceptance: '+label)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path, expected=None):
    path=Path(path); check('bounded source/metadata '+str(path),path.is_relative_to(R/'verification/cloud') and path.stat().st_size<=16*2**20)
    raw=path.read_bytes(); digest=sha(raw)
    if expected is not None: check('exact source/metadata '+str(path),digest==expected)
    if str(path) in checked: check('stable repeated source '+str(path),checked[str(path)]==digest)
    checked[str(path)]=digest; return raw
def load(raw,path):
    ns={'__name__':'_owned_source_fixture','__file__':str(path)}
    exec(compile(raw,str(path),'exec'),ns); return ns
def defs(raw):
    s=raw.decode(); return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(raw):
    return {n.targets[0].id:n.value for n in ast.parse(raw).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}

manifest=json.loads(read(T/'manifest.json','0849ef7b18637951a6e363c7144622d3a381aabc8f2683ec5bb13fc8179d518c'))
for path,digest in manifest['files'].items(): read(path,digest)
read(T/'freeze.json','d54990aaf9794992bbe5b229c524d16d1c66e7baddf36d442be04568a2a15fab')
builder_raw=read(T/'build.py'); builder=load(builder_raw,T/'build.py')
components={
 'compact_builder':read(E/'persistent-string-promotion-targeted-compact-metadata-source-v1/build.py'),
 'compact_fragment':read(E/'persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py'),
 'retained_summary':read(T/'retained_summary.py'),
 'integration_fragments':read(T/'integration_fragments.py')}
base_paths={
 'capture':E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py',
 'boundary':E/'persistent-string-promotion-final-boundary-review-source-v6/review.py',
 'writer':E/'persistent-string-promotion-gate-materialization-source-v5/materialize.py'}
baselines={k:read(p) for k,p in base_paths.items()}
pending=builder['pending_parameters']()
for role in baselines: reject('all-null parameters reject '+role,lambda role=role:builder['build_role'](role,baselines[role],components,pending))

# All descriptors below are owned fictional values, never written as acceptance
# or selected binding. Candidate source remains only an in-memory string.
p=copy.deepcopy(pending); prefix=str(H/'FICTIONAL_NOT_CREATED')
descriptor=lambda label:{'path':prefix+'/'+label,'sha256':'b'*64}
p['dependencies']={k:descriptor('dependency-'+k) for k in builder['DEPENDENCIES']}
p['physical_selection_count']=15311; p['physical_selection_bytes']=1857824235
p['paths']={role:{k:prefix+'/'+role+'/'+k for k in names} for role,names in builder['PATH_SLOTS'].items()}
p['paths']['capture']['DEST']=p['paths']['writer']['DEST']=prefix+'/bindings'
p['paths']['capture']['BINDING']=p['dependencies']['physical_selection']['path']
p['paths']['boundary']['SELF']=p['paths']['boundary']['HERE']+'/review.py'
p['paths']['boundary']['REPORT']=p['paths']['boundary']['OUT']+'/independent-final-boundary-review.json'
for key in ('CAPSULE','REPORT'): p['paths']['writer'][key]=p['paths']['boundary'][key]
p['paths']['writer']['PREPARATION_ACCEPTANCE']=p['paths']['boundary']['ROOT_PREPARATION_ACCEPTANCE']
p['paths']['boundary']['GATE']=prefix+'/bindings/root-one-shot-gate.json'
p['boundary_sources']={k:descriptor('source-'+k+'.py') for k in builder['SOURCE_RETARGETS']}
p['boundary_sources']['builder']=p['dependencies']['materializer']
p['boundary_sources']['preparation']={'path':p['paths']['capture']['SELF'],'sha256':'b'*64}
p['boundary_additional_controls']={d['path']:d['sha256'] for d in p['dependencies'].values()}
p['boundary_reviewer']='owned_source_fixture'
generated={}; conservation={}
fragment_defs=defs(components['integration_fragments']); retained_defs=defs(components['retained_summary'])
changed={'capture':'full_prepare','boundary':'replay_preparation','writer':'compare_prepared'}
compact=load(components['compact_builder'],E/'persistent-string-promotion-targeted-compact-metadata-source-v1/build.py')
for role,baseline in baselines.items():
    result,record=builder['build_role'](role,baseline,components,p)
    generated[role]=result; conservation[role]=record
    check('candidate remains parseable '+role,isinstance(ast.parse(result),ast.Module))
    old=defs(baseline); new=defs(result)
    check('only expected inherited functions changed '+role,{k for k in old if old[k]!=new[k]}=={'main',changed[role]})
    check('exact reviewed replacement '+role,new[changed[role]]==fragment_defs[changed[role]])
    for name,source in retained_defs.items():check('exact retained loader '+role+'/'+name,new[name]==source)
    extras={'compact_metadata_bytes','save_compact_metadata',*retained_defs}
    if role=='writer':extras.add('validate_materialized_summary')
    check('closed added definitions '+role,set(new)-set(old)==extras)
    for name in ('encode','envelope'):check('canonical serializer unchanged '+role+'/'+name,new[name]==old[name])
    a,b=assignments(baseline),assignments(result)
    for name in (('MAX_FILES','MAX_LEAF','MAX_TOTAL') if role!='boundary' else ('MIN_HEADROOM',)):
        check('resource constant conserved '+role+'/'+name,ast.dump(a[name])==ast.dump(b[name]))
    main=ast.parse(new['main']).body[0]
    calls=[n for n in ast.walk(main) if isinstance(n,ast.Call)]
    check('exact compact call count '+role,sum(isinstance(n.func,ast.Name) and n.func.id=='save_compact_metadata' for n in calls)==(1 if role=='boundary' else 3))
    check('no provider invocations introduced '+role,not any(isinstance(n.func,ast.Name) and n.func.id in ('create_owner','new_representation_provider') for n in calls))
    if role=='writer':
        call=[n for n in calls if isinstance(n.func,ast.Subscript) and isinstance(n.func.slice,ast.Constant) and n.func.slice.value=='materialize']
        check('one materialize with exact prepared tuple reuse',len(call)==1 and [(x.arg,ast.dump(x.value)) for x in call[0].keywords]==[('prepared_context',"Name(id='returned', ctx=Load())")])
        check('one post-materialize summary check',sum(isinstance(n.func,ast.Name) and n.func.id=='validate_materialized_summary' for n in calls)==1)
    check('source record explicitly held '+role,record['execution_authorization'] is False and record['remaining_AST_unchanged'] is True)
    reject('changed baseline rejected '+role,lambda role=role,baseline=baseline:builder['build_role'](role,baseline+b'\n',components,p))
check('boundary bootstrap loader unchanged',defs(generated['boundary'])['load_sources']==defs(baselines['boundary'])['load_sources'])
check('boundary bootstrap retains policy raw and parses JSON',"raws[str(path)]=raw" in defs(generated['boundary'])['load_sources'] and 'else:modules[name]=json.loads(raw)' in defs(generated['boundary'])['load_sources'])
for key,value in [('physical_selection_count',True),('physical_selection_count',16384),('physical_selection_count',0),('physical_selection_bytes',2**31+1),('physical_selection_bytes',False)]:
    bad=copy.deepcopy(p);bad[key]=value; reject('typed census '+key+' '+str(value),lambda bad=bad:builder['build_role']('capture',baselines['capture'],components,bad))
edge=copy.deepcopy(p);edge['physical_selection_count']=16383
check('history reserved slot at 16383',builder['validate_parameters'](edge,'capture') is edge)
for name in builder['DEPENDENCIES']:
    bad=copy.deepcopy(p);bad['dependencies'][name]=None
    reject('unresolved common dependency '+name,lambda bad=bad:builder['build_role']('capture',baselines['capture'],components,bad))
for key in components:
    bad=dict(components);bad[key]+=b'\n';reject('component mismatch '+key,lambda bad=bad:builder['build_role']('capture',baselines['capture'],bad,p))
bad=copy.deepcopy(p);bad['paths']['writer']['DEST']+='/wrong';reject('cross-role destination mismatch',lambda:builder['validate_parameters'](bad,'capture'))
bad=copy.deepcopy(p);bad['boundary_sources']['builder']=descriptor('other');reject('boundary MAT mismatch',lambda:builder['validate_parameters'](bad,'boundary'))
bad=copy.deepcopy(p);bad['boundary_additional_controls'].pop(p['dependencies']['physical_selection']['path']);reject('missing dependency closure',lambda:builder['validate_parameters'](bad,'boundary'))
partial=copy.deepcopy(p)
for role in ('boundary','writer'):partial['paths'][role]={k:None for k in builder['PATH_SLOTS'][role]}
partial['boundary_sources']={k:None for k in builder['SOURCE_RETARGETS']};partial['boundary_additional_controls']=None;partial['boundary_reviewer']=None
check('capture avoids future capture-source self-cycle',isinstance(builder['build_role']('capture',baselines['capture'],components,partial)[0],bytes))
reject('partial capture cannot generate boundary',lambda:builder['build_role']('boundary',baselines['boundary'],components,partial))

# Fixed public summary API exercised through the exact embedded retained loader.
# These are fictional byte assignments, not authenticated physical payloads.
summary_desc=builder['SUMMARY_SOURCE'];policy_desc=builder['POLICY']
summary_raw=read(summary_desc['path'],summary_desc['sha256']);policy_raw=read(policy_desc['path'],policy_desc['sha256']);policy=json.loads(policy_raw)
pins=dict(policy['required_physical_base']);buffers={path:b'' for path in pins}
for d,raw in ((summary_desc,summary_raw),(policy_desc,policy_raw)):pins[d['path']]=d['sha256'];buffers[d['path']]=raw
history={'schema':'FICTIONAL_OWNED_HISTORY','jobs':[]};encode=lambda value:(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
history_path=prefix+'/bindings/post-disposition-history.json';history_raw=encode(history)
def need(ok,message):
    if not ok:raise ValueError(message)
def exact(value,fields,message):need(type(value)is dict and set(value)==set(fields.split()),message)
def ref(path,digest):return {'path':str(path),'sha256':digest}
scope={'need':need,'hashlib':hashlib,'HISTORICAL_SUMMARY_SOURCE':summary_desc,'HISTORICAL_SUMMARY_POLICY':policy_desc}
exec(compile(components['retained_summary'],'owned-retained-functions','exec'),scope)
api,retained_policy=scope['historical_summary_api'](pins,buffers)
check('loader returns original immutable policy object',retained_policy is policy_raw)
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
def owned_summary(pinmap,bufmap,phases=('materializer.prepare',)):
    def coverage(tag,spec,represented,whole=False):return {'schema':'promotion_v13_historical_whole_map_coverage_v1' if whole else 'promotion_v13_historical_map_coverage_v1','policy_sha256':policy_desc['sha256'],'operation_tag':tag,'source_record':copy.deepcopy(spec['source_record']),'logical_map_sha256':spec['logical_map_canonical_sha256'],'represented_pairs_sha256':sha(canon(represented)),'represented_count':len(represented),'complete_represented_coverage':True,'proof_acceptance':False,'full_port_complete':False}
    evidence={}
    for phase in sorted(phases):
        maps={tag:coverage(tag,spec,{path:policy['G7']['selected_logical_obligations'][path]['sha256'] for path in spec['selected_paths']}) for tag,spec in policy['G7']['map_contexts'].items()}
        whole_maps={tag:coverage(tag,spec,spec['represented_refs'],True) for tag,spec in policy['whole_map_contexts'].items() if phase in spec['required_phases']}
        evidence[phase]={'maps':maps,'whole_maps':whole_maps,'whole_refs':{path:spec['whole']['sha256'] for path,spec in policy['whole_representations'].items()},'post_result_sha256':policy['fixed_post_replay']['expected_result_canonical_sha256'],'completed':True}
    total=sum(len(bufmap[path]) for path in pinmap)
    accounting={'schema':'promotion_v13_shared_operation_budget_accounting_v1','physical_file_count':len(pinmap),'physical_bytes':total,'index_reserved_bytes':16777216,'operation_work_reserved_bytes':0,'derived_whole_reserved_bytes':0,'charged_bytes':total+16777216,'retained_metadata_export_count':2*len(phases),'retained_accounting_export_count':len(phases),'poisoned':False,'active_operation':None,'active_scope':None,'active_phase':None,'completed_phases':sorted(phases),'current_filesystem_identity_claimed':False,'proof_acceptance':False,'full_port_complete':False}
    return {'schema':'promotion_v13_historical_representation_summary_v1','policy_sha256':policy_desc['sha256'],'g7_archive_verified':True,'phases':evidence,'current_filesystem_identity':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False,'accounting':accounting}
def validate(s,pm=pins,bm=buffers,mode='prepare-only'):return api['validate_summary'](s,policy_raw=policy_raw,phase_mode=mode,physical_pins=pm,physical_sizes=scope['historical_summary_sizes'](pm,bm))
check('public real-policy API accepts owned fictional summary',validate(owned_summary(pins,buffers)) is True)
for name,change in [('wrong accounting',lambda s:s['accounting'].__setitem__('physical_bytes',1)),('wrong phase',lambda s:s['phases'].__setitem__('guard.validate',{})),('missing whole',lambda s:s['phases']['materializer.prepare']['whole_refs'].pop(next(iter(policy['whole_representations'])))),('false logical coverage',lambda s:s.__setitem__('g7_archive_verified',False))]:
    bad=owned_summary(pins,buffers);change(bad);reject(name,lambda bad=bad:validate(bad))
for label,change in [('missing policy',lambda p,b:b.pop(policy_desc['path'])),('policy bytes mismatch',lambda p,b:b.__setitem__(policy_desc['path'],policy_raw+b' ')),('source pin mismatch',lambda p,b:p.__setitem__(summary_desc['path'],'0'*64)),('mutable policy buffer',lambda p,b:b.__setitem__(policy_desc['path'],bytearray(policy_raw)))]:
    pm,bm=dict(pins),dict(buffers);change(pm,bm);reject(label,lambda pm=pm,bm=bm:scope['historical_summary_api'](pm,bm))

complete={**pins,history_path:sha(history_raw)};complete_buffers={**buffers,history_path:history_raw}
fields=ast.literal_eval(assignments(generated['capture'])['PREPARATION_FIELDS'])
result={name:None for name in fields.split()};result.update(schema='persistent_string_promotion_v13_boundary_preparation_v1',history=history,history_ref=ref(history_path,sha(history_raw)),complete_input_refs=complete,historical_representation=owned_summary(complete,complete_buffers))
for name in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):result[name]=False
memory=SimpleNamespace(pins=complete,buffers=complete_buffers)
fake_source=b'def prepare(binding,buffers):\n return (binding["owned_result"],binding["owned_memory"],None,None,None,None,None)\n'
scope.update(digest=sha,encode=encode,ref=ref,exact=exact,DEST=Path(prefix+'/bindings'),HISTORY=Path(history_path),PREPARATION_FIELDS=fields,MATERIALIZER=Path(prefix+'/fictional-materializer.py'),MATERIALIZER_SHA=sha(fake_source))
exec(compile(components['integration_fragments'],'owned-integration-functions','exec'),scope)
binding={'input_refs':pins,'owned_result':result,'owned_memory':memory}
returned=scope['full_prepare'](fake_source,binding,buffers)
check('full_prepare exact owned return/history interface',returned==(result,history_raw,encode(result)))
different=dict(complete_buffers);different[summary_desc['path']]=bytes(bytearray(summary_raw))
check('negative fixture equal but distinct source object',different[summary_desc['path']]==summary_raw and different[summary_desc['path']] is not summary_raw)
badbinding={**binding,'owned_memory':SimpleNamespace(pins=complete,buffers=different)}
reject('full_prepare rejects substituted equal byte object',lambda:scope['full_prepare'](fake_source,badbinding,buffers))
badresult=copy.deepcopy(result);badresult['history_ref']['sha256']='0'*64
reject('full_prepare rejects wrong generated history',lambda:scope['full_prepare'](fake_source,{**binding,'owned_result':badresult},buffers))
extra=prefix+'/expanded-control';expanded={**complete,extra:sha(b'owned control')};expanded_buffers={**complete_buffers,extra:b'owned control'}
expanded_result=copy.deepcopy(result);expanded_result['complete_input_refs']=expanded;expanded_result['historical_representation']=owned_summary(expanded,expanded_buffers)
scope['compare_prepared'](expanded_result,result,expanded,expanded_buffers);check('writer compares changing physical census with equal logical witnesses',True)
bad=copy.deepcopy(expanded_result);bad['historical_representation']['accounting']['charged_bytes']-=1
reject('writer refuses stale accounting',lambda:scope['compare_prepared'](bad,result,expanded,expanded_buffers))
bad=copy.deepcopy(expanded_result);bad['history']={'wrong':True}
reject('writer refuses non-summary semantic drift',lambda:scope['compare_prepared'](bad,result,expanded,expanded_buffers))
materialized={'checked_boundary':{'historical_representation':owned_summary(expanded,expanded_buffers,('materializer.prepare','materializer.validate'))}}
scope['validate_materialized_summary'](materialized,expanded,expanded_buffers);check('writer validates exact second phase',True)
reject('writer materialized cannot retain prepare-only phase',lambda:scope['validate_materialized_summary']({'checked_boundary':{'historical_representation':expanded_result['historical_representation']}},expanded,expanded_buffers))
class Retained:
    pins=expanded; buffers=expanded_buffers
    def raw(self,d):need(self.pins[d['path']]==d['sha256'],'owned descriptor');return self.buffers[d['path']]
def fake_prepare(b,buf):
    need(b['input_refs']==expanded and buf is expanded_buffers,'exact retained interface')
    return (expanded_result,SimpleNamespace(pins=expanded,buffers=expanded_buffers),'checked','legacy','plan','base','previous')
modules={'builder':{'prepare':fake_prepare,'descriptor':lambda x:x,'encode':encode},'post':{'same':lambda a,b:encode(a)==encode(b)}}
replayed=scope['replay_preparation']({'input_refs':pins},result,Retained(),modules)
check('boundary replay exact retained interface',replayed==(expanded_result,'checked','legacy','base'))
badmodules=copy.deepcopy(modules)
badmodules['builder']['prepare']=lambda b,buf:(expanded_result,SimpleNamespace(pins={}),None,None,None,None,None)
reject('boundary refuses introduced or omitted memory leaf',lambda:scope['replay_preparation']({'input_refs':pins},result,Retained(),badmodules))

out={'schema':'promotion_v13_downstream_summary_integration_independent_checks_v1','check_count':len(checks),'checks':checks,'checked_files':checked,'generated_source_sha256':{role:sha(raw) for role,raw in generated.items()},'conservation':conservation,'fixture_scope':'Owned in-memory descriptors, candidates, maps, buffers and summaries. Only fixed source/policy metadata is real; no provider or real prepare/main, no physical payload authentication.','production_entrypoints_executed':False,'provider_called':False,'physical_payload_read':False,'actual_selection_emitted':False,'proof_acceptance':False,'full_port_complete':False}
with (H/'checks.json').open('x') as f:json.dump(out,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'check_count':len(checks),'checked_file_count':len(checked),'checks_sha256':sha((H/'checks.json').read_bytes()),'all_checks_passed':True}))
