"""Owned in-memory fictional fixtures; never execute capture, issue, writer, post or guard mains."""
import ast,copy,hashlib,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
ns={'__name__':'_root_post_source_generator_fixture','__file__':str(HERE/'build-source.py')}
exec(compile((HERE/'build-source.py').read_bytes(),str(HERE/'build-source.py'),'exec',dont_inherit=True,optimize=0),ns)
checks=[]
def check(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def rejects(call,label):
    try:call()
    except (ValueError,KeyError,TypeError,AssertionError):checks.append(label);return
    raise AssertionError('accepted hostile fixture: '+label)
baselines={name:ns['read_source'](ns['OLD']/name,sha)for name,sha in ns['BASELINES'].items()}
fragment=ns['read_source'](HERE/'current_base.py',ns['FRAGMENT_SHA']).decode()
migration=ns['read_source'](*ns['MIGRATION'])
tree=ast.parse(migration);selected={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
original=copy.deepcopy(selected['v10_current_plan']);v11=copy.deepcopy(selected['v11_current_plan'])
same=lambda a,b:json.dumps(a,sort_keys=True,separators=(',',':'),allow_nan=False)==json.dumps(b,sort_keys=True,separators=(',',':'),allow_nan=False)
env={'require':ns['need'],'same_json':same}
exec(compile(ast.Module(body=[original,v11],type_ignores=[]),'<only pinned pure projections>','exec',dont_inherit=True,optimize=0),env)
fn_env={'ast':ast,'need':ns['need'],'ref':ns['descriptor'],'E':ns['E'],'same':same}
exec(compile(fragment,'<current-base fragment>','exec',dont_inherit=True,optimize=0),fn_env)
current_base=fn_env['current_base'];fixed_migration=ns['descriptor'](*ns['MIGRATION'])
class FictionalReader:
    def __init__(self,recipe,current,source=migration):self.recipe=recipe;self.current=current;self.source=source;self.calls=[]
    def raw(self,value):
        check(value==fixed_migration,'projection requests exact pinned V11 migration');self.calls.append(('raw',copy.deepcopy(value)));return self.source
    def doc(self,value):
        check(value==self.current,'projection requests only exact fictional current recipe');self.calls.append(('doc',copy.deepcopy(value)));return copy.deepcopy(self.recipe)
def mat_ref(key):
    check(key=='source_migration','projection asks only source_migration');return copy.deepcopy(fixed_migration)
mat={'ref':mat_ref}
def ref(label):return {'path':'/fictional-owned-root/'+label,'sha256':hashlib.sha256(label.encode()).hexdigest()}
historical={'recipe':ref('historical-recipe'),'concrete_recipe':ref('historical-concrete'),'command_argv':['old','historical'],
    'expected_request_sha256':ref('historical-request')['sha256'],'build':'/fictional-owned-root/old-build','outer_log':'/fictional-owned-root/old-log','outer_evidence':'/fictional-owned-root/old-evidence',
    'resource_contract':{'leaf_bytes':268435456,'total_bytes':2147483648,'rss_limit':3221225472,'wall_time_seconds':300},
    'driver_sha256':ref('original-producer')['sha256'],'partial_certificate_sha256':ref('original-partial583')['sha256'],
    'expected_reuse':577,'expected_fresh':117,'predecessor':{'retained':ref('retained-predecessor'),'raw_exit':-15},
    'source_provenance':{'original_only':True},'unrelated_sentinel':['preserved',{'not_current':1}]}
def recipe(version):
    return {'schema':'persistent_string_promotion_v'+str(version)+'_recovery_source_plan_v1','concrete_recipe':ref('v'+str(version)+'-concrete'),
        'command_argv':['fictional','v'+str(version)],'expected_request':ref('v'+str(version)+'-request'),
        'destinations':{'build':'/fictional-owned-root/v'+str(version)+'-build','log':'/fictional-owned-root/v'+str(version)+'-log','outer_evidence':'/fictional-owned-root/v'+str(version)+'-evidence'},
        'resource_contract':copy.deepcopy(historical['resource_contract']),'producer':ref('original-producer'),'baseline_partial_result':ref('original-partial583'),'expected_reuse':577,'expected_fresh':117}
def recovery(version):
    value=ref('v'+str(version)+'-recipe');return {'recipe':value,'current_recipe':copy.deepcopy(value)}
r5,r6=recipe(5),recipe(6);p5,p6=recovery(5),recovery(6)
before=copy.deepcopy((historical,p5,p6,r5,r6))
prior=env['v10_current_plan'](historical,p5,r5);final=env['v11_current_plan'](prior,p6,r6)
reader=FictionalReader(r6,p6['current_recipe']);actual=current_base(reader,mat,p6,historical)
check(same(actual,final),'V5 prior then V11 final equals specialized direct original historical then V6')
check(same(actual,env['v11_current_plan'](historical,p6,r6)),'direct V11 pure current projection equals specialized V10 projection')
check((historical,p5,p6,r5,r6)==before,'projection does not mutate fixture inputs')
overwritten={'recipe','concrete_recipe','command_argv','expected_request_sha256','build','outer_log','outer_evidence'}
check({k for k in actual if actual[k]!=historical[k]}==overwritten,'exact seven current fields changed')
check(all(actual[k]==historical[k]for k in historical if k not in overwritten),'every predecessor origin and unrelated field preserved')
check([kind for kind,_ in reader.calls]==['raw','doc'],'only source and current recipe metadata read')
for key in sorted(overwritten):
    varied=copy.deepcopy(historical);varied[key]={'fictional_old_field':key}
    result=current_base(FictionalReader(r6,p6['current_recipe']),mat,p6,varied)
    check(same(result,final),'old current field is overwritten: '+key)
for key in ('driver_sha256','partial_certificate_sha256','expected_reuse','expected_fresh','resource_contract'):
    varied=copy.deepcopy(historical);varied[key]='wrong fictional origin/resource'
    rejects(lambda varied=varied:current_base(FictionalReader(r6,p6['current_recipe']),mat,p6,varied),'changed historical invariant '+key)
for key in ('producer','baseline_partial_result','expected_reuse','expected_fresh','resource_contract'):
    varied=copy.deepcopy(r6);varied[key]=ref('wrong')if key in ('producer','baseline_partial_result')else 'wrong'
    rejects(lambda varied=varied:current_base(FictionalReader(varied,p6['current_recipe']),mat,p6,historical),'changed current recipe invariant '+key)
for schema in (r5['schema'],'persistent_string_promotion_v7_recovery_source_plan_v1',None,True,6):
    varied=copy.deepcopy(r6);varied['schema']=schema
    rejects(lambda varied=varied:current_base(FictionalReader(varied,p6['current_recipe']),mat,p6,historical),'reject non-V6 schema '+repr(schema))
varied=copy.deepcopy(p6);varied['recipe']=ref('different')
rejects(lambda:current_base(FictionalReader(r6,p6['current_recipe']),mat,varied,historical),'recovery recipe alias mismatch')
for bad in ({'path':fixed_migration['path'].replace('-v11/','-v10/'),'sha256':fixed_migration['sha256']},{'path':fixed_migration['path'],'sha256':'0'*64}):
    rejects(lambda bad=bad:current_base(FictionalReader(r6,p6['current_recipe']),{'ref':lambda _:bad},p6,historical),'exact source descriptor rejects '+bad['sha256'][:8]+bad['path'])
pure=ast.get_source_segment(migration.decode(),selected['v10_current_plan'])
for label,changed in (
    ('missing function',pure.replace('def v10_current_plan(','def other(')),
    ('duplicated function',pure+'\n'+pure),
    ('missing old schema',pure.replace(r5['schema'],'wrong')),
    ('duplicated old schema literal',pure.replace('answer=dict(historical)',"unused='"+r5['schema']+"'\n    answer=dict(historical)")),
    ('inequality schema operator',pure.replace("recipe['schema']==","recipe['schema']!=")),
    ('wrong schema field',pure.replace("recipe['schema']","recipe['other']")),
):
    rejects(lambda changed=changed:current_base(FictionalReader(r6,p6['current_recipe'],changed.encode()),mat,p6,historical),'defensive selected AST rejection '+label)
specialized=copy.deepcopy(original)
nodes=[n for n in ast.walk(specialized)if isinstance(n,ast.Constant)and n.value==r5['schema']]
check(len(nodes)==1,'original V10 has one exact schema constant')
nodes[0].value=r6['schema'];norm_v11=copy.deepcopy(v11);norm_v11.name='v10_current_plan'
for node in ast.walk(norm_v11):
    if isinstance(node,ast.Constant)and node.value=='V11 fixed V6 recipe':node.value='V10 fixed V5 recipe'
    if isinstance(node,ast.Constant)and node.value=='V11 preserved producer/origin/resources':node.value='V10 preserved producer/origin/resources'
check(ast.dump(specialized)==ast.dump(norm_v11),'specialized function equals V11 function modulo name and original diagnostic strings')
template=json.loads((HERE/'parameters.template.json').read_bytes())
rejects(lambda:ns['render_post'](template,baselines,fragment),'pending descriptors refuse post generation')
rejects(lambda:ns['render_issue'](template,baselines),'pending actual acceptance refuses issue generation')
fictional=copy.deepcopy(template)
for key,path in ns['PATHS'].items():fictional['descriptors'][key]=ns['descriptor'](path,hashlib.sha256(('owned-fictional-'+key).encode()).hexdigest())
files,report=ns['render_post'](fictional,baselines,fragment);issues,issue_report=ns['render_issue'](fictional,baselines)
check(set(files)=={'review-writer.py','post-command-template.json','build-post-request.py'},'post source exact three in-memory outputs')
check(set(issues)=={'issue-request.py'},'issue source exact one in-memory output')
check(len(report['unchanged_definitions'])==25 and report['changed_definitions']==['current_base'],'all 25 other post definitions unchanged')
check(len(report['changed_module_assignments'])==10,'exact ten post source assignments changed')
new_template=json.loads(files['post-command-template.json']);old_template=json.loads(baselines['post-command-template.json'])
normalized=copy.deepcopy(new_template);normalized['argv'][5:8]=old_template['argv'][5:8]
check(normalized==old_template,'post template changes only argv source path and duplicate source SHA')
check(new_template['argv'][6]==new_template['argv'][7]==hashlib.sha256(files['review-writer.py']).hexdigest(),'duplicated post source digest equals generated exact bytes')
check(new_template['execution_authorization']is False and new_template['actual_acceptance']is None and new_template['actual_collection']is None,'post template no actual claim')
check(issue_report['unchanged_definitions']==['doc','ref','save'],'all issue helper definitions identical')
reverse=issues['issue-request.py'].decode()
for row in reversed(issue_report['literal_substitutions']):
    check(reverse.count(row['new'])==row['count'],'issue inverse substitution count '+row['old'][:48]);reverse=reverse.replace(row['new'],row['old'])
check(reverse.encode()==baselines['issue-request.py'],'issue entire original source recovered by literal inverse')
for key in ns['PATHS']:
    bad=copy.deepcopy(fictional);bad['descriptors'][key]=None
    stage=ns['render_issue']if key in ('root_request','preparation_acceptance')else ns['render_post']
    rejects(lambda bad=bad,stage=stage:stage(bad,baselines)if stage is ns['render_issue']else stage(bad,baselines,fragment),'missing required generator descriptor '+key)
for key in ('writer','writer_review','command','guard_command','terminal'):
    bad=copy.deepcopy(fictional);bad['descriptors'][key]['path']+='.wrong'
    rejects(lambda bad=bad:ns['render_post'](bad,baselines,fragment),'wrong fixed generator path '+key)
for key in ns['FALSE']:
    bad=copy.deepcopy(fictional);bad[key]=True
    rejects(lambda bad=bad:ns['render_post'](bad,baselines,fragment),'source authority flag refuses '+key)
check(all(not(ns['OUT']/name).exists()for name in files),'fictional post source never written to production output')
check(not(ns['OUT']/'issue-request.py').exists(),'fictional issue source never written')
print(json.dumps({'schema':'persistent_string_promotion_v6_root_post_source_fixture_checks_v1','checks_passed':len(checks),'checks':checks,'generator':ns['descriptor'](HERE/'build-source.py',hashlib.sha256((HERE/'build-source.py').read_bytes()).hexdigest()),'current_base_fragment':ns['descriptor'](HERE/'current_base.py',ns['FRAGMENT_SHA']),'migration':fixed_migration,'fixture_scope':'Owned fictional in-memory recipes; real source bytes parsed, never source runtime mains.','actual_issue_capture_materialize_post_guard_or_scan_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
