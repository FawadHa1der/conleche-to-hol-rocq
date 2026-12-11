"""Owned in-memory source fixtures. No driver, capture, prepare, scan or helper main runs."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent
g={'__name__':'_inert_boundary_driver_generator','__file__':str(H/'build-source.py')}
exec(compile((H/'build-source.py').read_bytes(),str(H/'build-source.py'),'exec',dont_inherit=True,optimize=0),g)
checks=[]
def check(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def reject(call,label):
    try:call()
    except (ValueError,TypeError,KeyError):checks.append(label);return
    raise AssertionError('accepted hostile fictional fixture '+label)
baselines={name:g['source_read'](g['OLD']/name,d)for name,d in g['BASELINES'].items()}
parameters=json.loads((H/'parameters.template.json').read_bytes())
reject(lambda:g['validate_parameters'](parameters),'pending source refs reject generation')
fixture=copy.deepcopy(parameters)
for key,path in g['PATHS'].items():
    fixture['descriptors'][key]=g['ref'](path,g['FIXED'].get(key,hashlib.sha256(('owned-fictional-'+key).encode()).hexdigest()))
fixture['descriptors']['binding']=g['ref'](g['E']/'persistent-string-promotion-boundary-selection-v8-draft/fictional-binding.json',hashlib.sha256(b'owned-fictional-binding').hexdigest())
refs=fixture['descriptors'];g['validate_parameters'](fixture)
metadata={}
for key,required in (
    ('builder_root',('builder',)),('collector_root',('collector','scan_template')),
    ('preparation_root',('preparation','preparation_template','preparation_contract','builder','builder_root')),
    ('writer_root',('builder','builder_root')),
):
    pins={refs[name]['path']:refs[name]['sha256']for name in required}
    if key=='writer_root':pins.update(g['WRITER_PINS'])
    metadata[key]={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':pins,'proof_acceptance':False,'full_port_complete':False}
metadata['selection_root']={'issuer':'root','binding':refs['binding'],'post_disposition_command_jobs':7,'declared_worker_groups':467,'declared_control_pids':42,'proof_acceptance':False,'full_port_complete':False}
metadata['binding']={'post_disposition_jobs':[{'session_id':v}for v in (72360,87689,35992,None,46479,73700,64642)],'proof_acceptance':False,'full_port_complete':False}
metadata['preparation_acceptance_contract']=json.loads(g['source_read'](refs['preparation_acceptance_contract']['path'],refs['preparation_acceptance_contract']['sha256']))
before=copy.deepcopy((fixture,baselines,metadata));files,conservation=g['render'](fixture,baselines,metadata)
check((fixture,baselines,metadata)==before,'pure generator leaves all input records and raw bytes untouched')
check(set(files)=={'review.py','command-template.json','capsule-template.json','terminal-collection-contract.json','writer-closure-requirements.json','conservation.json','CONTRACT.json'},'exact seven candidate source outputs only')
check(len(conservation['changed_assignments'])==8 and len(conservation['unchanged_definitions'])==22,'eight assignments and22 definitions')
old_tree,new_tree=ast.parse(baselines['review.py']),ast.parse(files['review.py'])
def definitions(tree,raw):return {node.name:ast.get_source_segment(raw.decode(),node)for node in tree.body if isinstance(node,(ast.FunctionDef,ast.ClassDef))}
check(definitions(old_tree,baselines['review.py'])==definitions(new_tree,files['review.py']),'independently compared all22 definition source bytes')
check(conservation['all22_definitions_byte_identical']and conservation['other_module_AST_identical'],'full module frame conserved')
old_sources,old_controls=g['initial_tables'](baselines['review.py']);new_sources,new_controls=g['initial_tables'](files['review.py'])
changed_sources={'builder','collector','scan_template','preparation','preparation_template','preparation_contract','preparation_acceptance_contract'}
check(set(old_sources)==set(new_sources),'same eleven source roles')
check({key for key in old_sources if old_sources[key]!=new_sources[key]}==changed_sources,'exact seven dependency descriptors changed')
for key in changed_sources:check(new_sources[key]==(Path(refs[key]['path']),refs[key]['sha256']),'new exact source role '+key)
check(new_sources['capture']==old_sources['capture']and new_sources['post']==old_sources['post']and new_sources['outer']==old_sources['outer'],'canonical capture terminal validator and outer bootstrap unchanged')
check(len(new_controls)==4 and len(conservation['historical_control_pins_preserved'])==2,'two historical controls retained andtwo new source controls')
for path,digest in conservation['historical_control_pins_preserved'].items():check(old_controls[path]==digest==new_controls[path],'unchanged historical control '+path)
command=json.loads(files['command-template.json']);old_command=json.loads(baselines['command-template.json'])
normalized=copy.deepcopy(command);normalized['argv'][5:8]=old_command['argv'][5:8];normalized['capsule_path']=old_command['capsule_path']
check(normalized==old_command,'command only sourcepath duplicateSHA andcapsulepath differ')
check(len(command['argv'])==9 and command['argv'][6]==command['argv'][7]==hashlib.sha256(files['review.py']).hexdigest()and command['argv'][8]is None,'exact nine argument handoff withone actualhash unresolved')
terminal=json.loads(files['terminal-collection-contract.json']);old_terminal=json.loads(baselines['terminal-collection-contract.json'])
normalized=copy.deepcopy(terminal)
for key in ('collection_path','outcome_path'):normalized[key]=old_terminal[key]
check(normalized==old_terminal,'terminal contract changesonlytwo destinationpaths')
check(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc']and len(terminal['collection_fields'])==11,'complete11field terminal andtimestampedpolls unchanged')
capsule=json.loads(files['capsule-template.json']);old_capsule=json.loads(baselines['capsule-template.json'])
check(set(capsule)==set(old_capsule)and len(capsule)==20,'same20fieldcapsuleframe')
check(capsule['source']==conservation['source']and capsule['original_binding']==refs['binding'],'capsule exactnewsource androotselectedbinding')
for key in ('root_source_review','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):
    check(capsule[key]['sha256']is None,'actual orfuture driver review SHA remains null '+key)
check(capsule['input_refs']=={}and capsule['recorded_utc']is None,'no actual closedinput map orissuance time invented')
for key in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete'):check(capsule[key]is False,'capsule authority remainsfalse '+key)
closure=json.loads(files['writer-closure-requirements.json'])
check(closure['required_writer_root_checked_files']==metadata['writer_root']['checked_files'],'entire writer rootsourcecontext retained asclosureobligation')
check(closure['source_context_entries_rehashed']==0 and closure['actual_records_read']is False,'writer context referenced maps notfollowed')
check(closure['fixed_source_control_pins']=={**g['WRITER_PINS'],refs['writer_root']['path']:refs['writer_root']['sha256']},'exact frozen writer sources andnewrootreview')
contract=json.loads(files['CONTRACT.json'])
check(contract['actual_prepared_history_hash']is contract['actual_capture_acceptance_hash']is contract['actual_capsule_hash']is None,'noactualhistoryacceptancecapsuleSHAguessed')
check((contract['support_history_job_count'],contract['support_history_leader_count'],contract['support_history_control_count'])==(7,467,42),'supportcensus explicitonly')
for key in refs:
    bad=copy.deepcopy(fixture);bad['descriptors'][key]=None
    reject(lambda bad=bad:g['validate_parameters'](bad),'missingrequiredsource descriptor '+key)
for key in g['PATHS']:
    bad=copy.deepcopy(fixture);bad['descriptors'][key]['path']+='.wrong'
    reject(lambda bad=bad:g['validate_parameters'](bad),'wrongfixedsource path '+key)
for key in g['FIXED']:
    bad=copy.deepcopy(fixture);bad['descriptors'][key]['sha256']='0'*64
    reject(lambda bad=bad:g['validate_parameters'](bad),'changedcompletedsource SHA '+key)
for key in g['FALSE']:
    bad=copy.deepcopy(fixture);bad[key]=True
    reject(lambda bad=bad:g['validate_parameters'](bad),'falseauthorityparameter required '+key)
for key in ('builder_root','collector_root','preparation_root','writer_root'):
    for field,value in (('source_review_passed',False),('blocking_findings',['fictional block']),('proof_acceptance',True),('checked_files',{})):
        bad=copy.deepcopy(metadata);bad[key][field]=value
        reject(lambda bad=bad:g['render'](fixture,baselines,bad),'changedsourceclearance '+key+'/'+field)
for field,value in (('post_disposition_command_jobs',6),('declared_worker_groups',466),('declared_control_pids',41),('declared_control_pids',True)):
    bad=copy.deepcopy(metadata);bad['selection_root'][field]=value
    reject(lambda bad=bad:g['render'](fixture,baselines,bad),'wrongtypedhistoricalcensus '+field+'/'+str(value))
for sessions in ([72360,87689,35992,46479,73700,64642],[72360,87689,35992,0,46479,73700,64642],[72360,87689,35992,None,46479,64642,73700]):
    bad=copy.deepcopy(metadata);bad['binding']['post_disposition_jobs']=[{'session_id':v}for v in sessions]
    reject(lambda bad=bad:g['render'](fixture,baselines,bad),'missingnullchangednulloroutoforderhistory '+str(sessions))
for field in ('future_record_path','history_path','preparation_result_path','tool_terminal_collection_path'):
    bad=copy.deepcopy(metadata);bad['preparation_acceptance_contract'][field]+='.wrong'
    reject(lambda bad=bad:g['render'](fixture,baselines,bad),'wrongacceptancecontractroute '+field)
check(all(not(g['H']/name).exists()for name in files),'fictional candidatebytes neverwritten toproductionpaths')
print(json.dumps({'schema':'persistent_string_promotion_boundary_driver_v4_generator_checks_v1','checks_passed':len(checks),'checks':checks,
    'generator':g['ref'](H/'build-source.py',hashlib.sha256((H/'build-source.py').read_bytes()).hexdigest()),
    'baseline':g['ref'](g['OLD']/'review.py',g['BASELINES']['review.py']),
    'fixture_scope':'Owned fictional in-memory metadata; actual pinned source bytes parsed only; no production entrypoint executed.',
    'actual_payloads_read_or_prepare_capture_scan_gate_called':False,**g['FALSE']},sort_keys=True))
