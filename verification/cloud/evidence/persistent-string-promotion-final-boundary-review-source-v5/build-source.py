"""Parameterized driverV5 scaffold from exact corrected V4 generator; no runtime execution."""
import argparse,ast,copy,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-source-v5';OLD=E/'persistent-string-promotion-final-boundary-review-source-v4'
CAPSULE=C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json';ROOT_REVIEW=C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json';OUT=E/'persistent-string-promotion-final-boundary-review-v7';ROOT_LAUNCH=E/'persistent-string-promotion-final-boundary-review-root-launch-v7';DEST=E/'persistent-string-promotion-boundary-bindings-v7';PREPARATION_ACCEPTANCE=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'
BASELINES={'review.py': '60f531b28c5cc289828336c6e6ddda33f8d013b20803733918b4468a17779209', 'command-template.json': '3f98f44a22340dda3c3ba0eb4fb4b78561a8313939509e9bca1b95b595920589', 'capsule-template.json': 'd66e9a85f84109e8f0651d0e69d0be1d315135de94e5d7f2fa16c4022fd38073', 'terminal-collection-contract.json': '89adcd7cfa22a17cfa11f446f4d1f7a11306f084b3e04a5d3de80d3eb4c7398c'}
PATHS={'builder':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py'),'builder_root':Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-builder-root-source-review-v7.json'),'capture':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-source-v5/canonical_capture.py'),'preparation':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v8/prepare.py'),'preparation_template':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v8/command-template.json'),'preparation_contract':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v8/terminal-collection-contract.json'),'preparation_root':Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-preparation-root-source-review-v8.json'),'collector':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-source-v6/collector.py'),'scan_template':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-source-v6/command-template.json'),'collector_root':Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-final-absence-root-source-review-v6.json'),'writer_root':Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-gate-materialization-root-source-review-v4.json'),'selection_root':None,'binding':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json'),'selected_history':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v9-draft/history-selection.json'),'preparation_acceptance_contract':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json'),'writer_source':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v4/materialize.py'),'writer_command':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v4/command-template.json'),'writer_request':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v4/root-request-template.json'),'writer_guard_command':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v4/guard-command-template.json'),'writer_terminal':Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v4/terminal-collection-contract.json')}
FIXED={'capture': '7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4', 'preparation_acceptance_contract': 'c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231'}
WRITER_ROLES=['writer_source', 'writer_command', 'writer_request', 'writer_guard_command', 'writer_terminal']
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def need(value,message):
    if not value:raise ValueError(message)

def sha(raw):return hashlib.sha256(raw).hexdigest()

def encode(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()

def ref(path,digest):return {'path':str(path),'sha256':digest}

def descriptor(value,path=None):
    need(type(value)is dict and set(value)=={'path','sha256'},'exact concrete descriptor')
    p=value['path'];d=value['sha256']
    need(type(p)is str and p.startswith(str(R)+'/')and str(Path(p))==p and '\x00'not in p and '\\'not in p and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical repository descriptor')
    need(type(d)is str and re.fullmatch('[0-9a-f]{64}',d)is not None,'concrete full SHA')
    if path is not None:need(p==str(path),'exact fixed descriptor path')
    return value

def node_key(node):return ast.dump(node,include_attributes=False)

def assignment(node):return node.targets[0].id if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)else None

def rewrite(raw,changes):
    offsets=[0]
    for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
    edits=[];found={key:0 for key in changes}
    for node in ast.parse(raw).body:
        key=assignment(node)
        if key in changes:
            found[key]+=1;edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,(key+'='+changes[key]).encode()))
    need(all(count==1 for count in found.values()),'one exact changed assignment each')
    for first,last,replacement in sorted(edits,reverse=True):raw=raw[:first]+replacement+raw[last:]
    return raw

def initial_tables(raw):
    tree=ast.parse(raw);tables={}
    for key in ('SOURCES','REQUIRED_CONTROL_PINS'):
        nodes=[n for n in tree.body if assignment(n)==key];need(len(nodes)==1,'one old source table '+key)
        tables[key]=eval(compile(ast.Expression(nodes[0].value),'<pinned source constants only>','eval'),{'Path':Path})
    return tables['SOURCES'],tables['REQUIRED_CONTROL_PINS']

def validate_review(value,pins):
    need(value['issuer']=='root'and value['source_review_passed']is True and value['blocking_findings']==[],'real root source clearance')
    need(value['proof_acceptance']is value['full_port_complete']is False,'no root source proof authority')
    need(type(value['checked_files'])is dict and all(value['checked_files'].get(p)==d for p,d in pins.items()),'root source exact dependency pins')

def repr_path(path):return 'Path('+repr(str(path))+')'

def validate_parameters(value):
    need(type(value) is dict and set(value)=={'schema','descriptors','post_disposition_job_sessions',*FALSE},'exact V5 source parameters')
    need(value['schema']=='persistent_string_promotion_boundary_driver_v5_source_parameters_v1' and all(value[k] is False for k in FALSE),'inert V5 source parameters')
    refs=value['descriptors'];need(type(refs) is dict and set(refs)==set(PATHS),'complete concrete descriptor slots')
    for key,path in PATHS.items():
        descriptor(refs[key],path)
        if key=='selection_root':
            p=Path(refs[key]['path']);need(p.parent==C and re.fullmatch(r'persistent-string-promotion-boundary-selection-root-draft-review-v[1-9][0-9]*\.json',p.name),'role-specific selection root path')
    for key,h in FIXED.items():need(refs[key]['sha256']==h,'fixed additive component '+key)
    sessions=value['post_disposition_job_sessions']
    need(type(sessions) is list and len(sessions)==11 and all(x is None or type(x) is int and x>0 for x in sessions),'exact eleven typed job-session positions retain nulls')
    return refs
def retarget_counts(raw):
    need(sha(raw)==BASELINES['review.py'],'fixed driverV4 runtime baseline')
    tree=ast.parse(raw);offsets=[0]
    for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
    edits=[];owners=[]
    for fn in tree.body:
        if isinstance(fn,ast.FunctionDef):
            for node in ast.walk(fn):
                if isinstance(node,ast.Constant) and type(node.value) is int and node.value==8192:
                    edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset));owners.append(fn.name)
    need(owners==['capsule_pins','main'],'exact two driver finite-map count predicates')
    for first,last in sorted(edits,reverse=True):raw=raw[:first]+b'16384'+raw[last:]
    return raw
def conserved(old,new,changes):
    patched=retarget_counts(old);a,b=ast.parse(patched),ast.parse(new)
    def defs(t,raw):return {n.name:(node_key(n),ast.get_source_segment(raw.decode(),n)) for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    da,db=defs(a,patched),defs(b,new);original=defs(ast.parse(old),old)
    need(len(da)==22 and da==db,'all22 definitions exact after two authorized count literals')
    unchanged=sorted(n for n in original if original[n]==db[n])
    need(len(unchanged)==20 and set(original)-set(unchanged)=={'capsule_pins','main'},'twenty runtime definitions byte-identical')
    for n in ('capsule_pins','main'):
        need(original[n][1].count('8192')==1 and original[n][1].replace('8192','16384')==db[n][1],'only count literal in '+n)
    need([node_key(n) for n in a.body if assignment(n) not in changes]==[node_key(n) for n in b.body if assignment(n) not in changes],'every other runtime module AST conserved')
    selected={assignment(n):n for n in b.body if assignment(n) in changes}
    need(set(selected)==set(changes),'same assignment domain')
    for key,value in changes.items():need(node_key(selected[key].value)==node_key(ast.parse(value,mode='eval').body),'exact module replacement '+key)
    return unchanged
def validate_metadata(refs,metadata,parameters):
    for key,required in [('builder_root',('builder',)),('collector_root',('collector','scan_template')),('preparation_root',('preparation','preparation_template','preparation_contract','builder','builder_root'))]:
        validate_review(metadata[key],{refs[n]['path']:refs[n]['sha256'] for n in required})
    writer_pins={refs[k]['path']:refs[k]['sha256'] for k in WRITER_ROLES}
    validate_review(metadata['writer_root'],{**writer_pins,refs['builder']['path']:refs['builder']['sha256'],refs['builder_root']['path']:refs['builder_root']['sha256']})
    selection=metadata['selection_root'];need(selection['issuer']=='root' and selection['binding']==refs['binding'],'root-reviewed exact next binding')
    need(selection['proof_acceptance'] is selection['full_port_complete'] is False,'selection no proof authority')
    for key,n in [('post_disposition_command_jobs',11),('declared_worker_groups',585),('declared_control_pids',59)]:
        need(type(selection[key]) is int and selection[key]==n,'complete V12 support census '+key)
    binding=metadata['binding'];history=metadata['selected_history']
    need(binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1' and binding['proof_acceptance'] is binding['full_port_complete'] is False,'conserved root binding protocol')
    need(type(binding['post_disposition_jobs']) is list and len(binding['post_disposition_jobs'])==11 and [j['session_id'] for j in binding['post_disposition_jobs']]==parameters['post_disposition_job_sessions'],'exact eleven typed jobs and null session positions')
    need(history['binding']==refs['binding'] and history['jobs']==binding['post_disposition_jobs'] and history['proof_acceptance'] is history['full_port_complete'] is False,'selected complete history')
    need(type(history['leaders']) is list and len(history['leaders'])==585 and type(history['control_pids']) is list and len(history['control_pids'])==59 and history['control_pids']==sorted(binding['all_known_control_pids']),'selected full585/59 vectors')
    need(history['post_disposition_sessions']==sorted({x for x in parameters['post_disposition_job_sessions'] if x is not None}),'complete positive session union without dropping null jobs')
    contract=metadata['preparation_acceptance_contract']
    need(contract['schema']=='persistent_string_promotion_boundary_preparation_root_acceptance_source_contract_v2' and contract['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2' and len(contract['exact_fields'])==24,'unchanged24-field actual acceptance contract')
    need(contract['future_record_path']==str(PREPARATION_ACCEPTANCE) and contract['history_path']==str(DEST/'post-disposition-history.json') and contract['preparation_result_path']==str(DEST/'preparation-result.json') and contract['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v9/tool-terminal-collection.json'),'fresh capture acceptance paths')
def source_read(path,digest):
    path=Path(path);s=path.lstat()
    need(path.is_relative_to(C) and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and path.resolve(strict=True)==path and 0<s.st_size<=16*2**20,'bounded canonical source metadata before read')
    raw=path.read_bytes();need(sha(raw)==digest,'exact pinned source metadata');return raw
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--parameters-path',required=True);parser.add_argument('--parameters-sha256',required=True);args=parser.parse_args()
    parameter_ref=descriptor(ref(args.parameters_path,args.parameters_sha256));need(Path(parameter_ref['path']).parent==H,'owned parameters')
    raw=source_read(parameter_ref['path'],parameter_ref['sha256']);value=json.loads(raw);refs=validate_parameters(value)
    baselines={name:source_read(OLD/name,h) for name,h in BASELINES.items()}
    metadata={}
    for key,value_ref in refs.items():
        raw=source_read(value_ref['path'],value_ref['sha256'])
        if key.endswith('_root') or key in ('binding','selected_history','preparation_acceptance_contract'):metadata[key]=json.loads(raw)
    original_sources,_=initial_tables(baselines['review.py'])
    for key,(path,h) in original_sources.items():
        if key not in ('capture','builder','collector','scan_template','preparation','preparation_template','preparation_contract','preparation_acceptance_contract'):source_read(path,h)
    files,conservation=render(value,baselines,metadata)
    generation={'schema':'persistent_string_promotion_final_boundary_review_source_generation_v5','parameters':parameter_ref,'generator':ref(Path(__file__).resolve(),sha(Path(__file__).read_bytes())),'files':{str(H/name):sha(raw) for name,raw in files.items()},'source':conservation['source'],'source_descriptors':refs,'runtime_referenced_maps_followed':False,'actual_runtime_operations':False,**FALSE}
    files['source-generation.json']=encode(generation)
    for name in files:need(not(H/name).exists() and not(H/name).is_symlink(),'exclusive source candidate output')
    for name,raw in files.items():
        with(H/name).open('xb') as f:f.write(raw)
    print(json.dumps({'source':conservation['source'],'files':generation['files'],'generation':ref(H/'source-generation.json',sha(files['source-generation.json'])),**FALSE},sort_keys=True))

def render(value,baselines,metadata):
    refs=validate_parameters(value);validate_metadata(refs,metadata,value)
    old=baselines['review.py'];sources,controls=initial_tables(old);writer_pins={refs[k]['path']:refs[k]['sha256'] for k in WRITER_ROLES}
    for key in ('capture','builder','collector','scan_template','preparation','preparation_template','preparation_contract','preparation_acceptance_contract'):
        sources[key]=(Path(refs[key]['path']),refs[key]['sha256'])
    del controls[str(C/'persistent-string-promotion-boundary-builder-root-source-review-v6.json')]
    del controls[str(C/'persistent-string-promotion-final-absence-root-source-review-v5.json')]
    controls.update({refs[key]['path']:refs[key]['sha256']for key in ('builder_root','collector_root')})
    changes={'HERE':repr_path(H),'CAPSULE':repr_path(CAPSULE),'ROOT_REVIEW':repr_path(ROOT_REVIEW),'OUT':repr_path(OUT),
        'GATE':repr_path(DEST/'root-one-shot-gate.json'),'SOURCES':'{'+',\n'.join(repr(key)+':('+repr_path(path)+','+repr(digest)+')'for key,(path,digest)in sources.items())+'}',
        'REQUIRED_CONTROL_PINS':repr(controls),'ROOT_PREPARATION_ACCEPTANCE':repr_path(PREPARATION_ACCEPTANCE)}
    need(len(changes)==8,'only eight driver module assignments')
    new=rewrite(retarget_counts(old),changes);names=conserved(old,new,changes);compile(new,'<inert boundary driver V5>','exec',dont_inherit=True,optimize=0)
    source_ref=ref(H/'review.py',sha(new))
    command=copy.deepcopy(json.loads(baselines['command-template.json']))
    need(len(command['argv'])==9 and command['argv'][5]==str(OLD/'review.py')and command['argv'][6]==command['argv'][7]==BASELINES['review.py']and command['argv'][8]is None,'exact old nine-argument command')
    command['argv'][5:8]=[source_ref['path'],source_ref['sha256'],source_ref['sha256']];command['capsule_path']=str(CAPSULE)
    capsule=copy.deepcopy(json.loads(baselines['capsule-template.json']))
    capsule.update(source=source_ref,root_source_review=ref(ROOT_REVIEW,None),original_binding=refs['binding'],
        original_preparation=ref(DEST/'preparation-result.json',None),
        preparation_collection=ref(E/'persistent-string-promotion-boundary-preparation-root-launch-v9/tool-terminal-collection.json',None),
        preparation_outcome=ref(E/'persistent-string-promotion-boundary-preparation-v9/outcome.json',None),
        scan_activation=ref(C/'persistent-string-promotion-final-absence-root-disposition-v7.json',None),
        scan_collection=ref(E/'persistent-string-promotion-final-absence-root-launch-v7/tool-terminal-collection.json',None),
        scan_outcome=ref(E/'persistent-string-promotion-final-absence-v7/outcome.json',None),
        scan_raw=ref(E/'persistent-string-promotion-final-absence-v7/raw-scan.json',None),
        final_absence=ref(E/'persistent-string-promotion-final-absence-v7/root-one-shot-absence.json',None))
    need(len(capsule)==20 and capsule['recorded_utc']is None and capsule['input_refs']=={}and all(capsule[key]is False for key in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete')),'inert unchanged capsule frame')
    terminal=copy.deepcopy(json.loads(baselines['terminal-collection-contract.json']))
    terminal['collection_path']=str(ROOT_LAUNCH/'tool-terminal-collection.json');terminal['outcome_path']=str(OUT/'outcome.json')
    need(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'],'full actual timestamped poll wrappers remain required')
    writer_context=metadata['writer_root']['checked_files'];fixed_writer={**writer_pins,refs['writer_root']['path']:refs['writer_root']['sha256']}
    closure={'schema':'persistent_string_promotion_final_boundary_review_writer_closure_requirements_v1','source_only':True,
        'required_writer_root_source_review':refs['writer_root'],'required_writer_root_source_review_path':refs['writer_root']['path'],'required_writer_root_source_review_sha256':refs['writer_root']['sha256'],
        'fixed_source_control_pins':fixed_writer,'required_writer_root_checked_files':writer_context,'root_source_context_entries':len(writer_context),'source_context_entries_rehashed':0,
        'root_driver_source_clearance_obligation':'Include every fixed writer descriptor, writer root review and complete checked_files map in the root driver clearance; unchanged source_clearance requires this entire map in the future capsule.',
        'cycle_boundary':'Actual writer request, issuance, gate, boundary terminal acceptance and peer outputs/collections remain outside the input map.',
        'runtime_enforcement':'Unchanged driver source_clearance and writer derive_final_map.', 'actual_records_read':False,**FALSE}
    conservation={'schema':'persistent_string_promotion_boundary_driver_v5_source_conservation_v1','baseline':ref(OLD/'review.py',BASELINES['review.py']),
        'source':source_ref,'changed_assignments':sorted(changes),'unchanged_definitions':names,'all20_definitions_byte_identical':True,'authorized_count_literal_changes':[{'function':'capsule_pins','before':8192,'after':16384},{'function':'main','before':8192,'after':16384}],'other_module_AST_identical_after_count_and_assignment_changes':True,
        'source_dependencies':{str(p):d for p,d in sources.values()},'historical_control_pins_preserved':{p:d for p,d in controls.items()if p not in (refs['builder_root']['path'],refs['collector_root']['path'])},
        'actual_payloads_read_or_prepare_capture_scan_gate_called':False,**FALSE}
    files={'review.py':new,'command-template.json':encode(command),'capsule-template.json':encode(capsule),'terminal-collection-contract.json':encode(terminal),
        'writer-closure-requirements.json':encode(closure),'conservation.json':encode(conservation)}
    contract={'schema':'persistent_string_promotion_final_boundary_review_source_contract_v5','source':source_ref,
        'templates':{name:ref(H/name,sha(raw))for name,raw in files.items()if name.endswith('template.json')or name=='terminal-collection-contract.json'},
        'fixed_source_dependencies':conservation['source_dependencies'],'source_clearances':{key:refs[key]for key in ('builder_root','collector_root','preparation_root','writer_root','selection_root')},
        'original_binding':refs['binding'],'support_history_job_count':11,'support_history_leader_count':585,'support_history_control_count':59,
        'actual_prepared_history_hash':None,'actual_capture_acceptance_hash':None,'actual_capsule_hash':None,
        'history_rule':'Every eleven-job record and complete585/59 leader/control/session vector is rederived by full MAT7.prepare using V12 history and compared byte-for-byte. No prepared-history hash is inferred from root support history.',
        'scope':'Exactly eight module assignments and two8192-to16384 count literals;20 definitions byte-identical and the other two differ only at those literals. Physical/terminal/freshness/resource/frame/cycle checks preserved; runtime authority separate.',**FALSE}
    files['CONTRACT.json']=encode(contract)
    return files,conservation

if __name__=='__main__':main()
