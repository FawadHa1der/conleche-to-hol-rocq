"""Generate inert boundary driver V4 from V3; never run physical capture or preparation."""
import argparse,ast,copy,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-source-v4'
GENERATOR_H=H/'retry-v2'
OLD=E/'persistent-string-promotion-final-boundary-review-source-v3'
CAPSULE=C/'persistent-string-promotion-final-boundary-review-root-capsule-v6.json'
ROOT_REVIEW=C/'persistent-string-promotion-final-boundary-review-root-source-review-v4.json'
OUT=E/'persistent-string-promotion-final-boundary-review-v6'
ROOT_LAUNCH=E/'persistent-string-promotion-final-boundary-review-root-launch-v6'
DEST=E/'persistent-string-promotion-boundary-bindings-v6'
PREPARATION_ACCEPTANCE=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'
BASELINES={'review.py':'119cc32ffd653b94b94ee329caedcff01f34f5e2eedff4514a690d9e45a84177',
    'command-template.json':'f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31',
    'capsule-template.json':'b4a2227fabfcaaa901a1daff503a9d010cfb2cdfd312b2ed64b9e9ee2664bbf0',
    'terminal-collection-contract.json':'0e9e9f549f669518378c22a8852c9abe5bdf4e5d034221c0bcd37b9330f09be0'}
PATHS={
    'builder':E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py',
    'builder_root':C/'persistent-string-promotion-boundary-builder-root-source-review-v6.json',
    'preparation':E/'persistent-string-promotion-boundary-preparation-source-v7/prepare.py',
    'preparation_template':E/'persistent-string-promotion-boundary-preparation-source-v7/command-template.json',
    'preparation_contract':E/'persistent-string-promotion-boundary-preparation-source-v7/terminal-collection-contract.json',
    'preparation_root':C/'persistent-string-promotion-boundary-preparation-root-source-review-v7.json',
    'collector':E/'persistent-string-promotion-final-absence-source-v5/collector.py',
    'scan_template':E/'persistent-string-promotion-final-absence-source-v5/command-template.json',
    'collector_root':C/'persistent-string-promotion-final-absence-root-source-review-v5.json',
    'writer_root':C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json',
    'selection_root':C/'persistent-string-promotion-boundary-selection-root-draft-review-v7.json',
    'preparation_acceptance_contract':E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json',
}
FIXED={'builder':'ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd',
    'builder_root':'e36f17b3559704658800fb9a07eaa101414d656acbb7d10899180b2639f0f280',
    'preparation_acceptance_contract':'1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d'}
WRITER_DIR=E/'persistent-string-promotion-gate-materialization-source-v3'
WRITER_PINS={str(WRITER_DIR/name):sha for name,sha in {
    'materialize.py':'9847b8bd2c0b364cb9a1580fa7aa763074f0eec42aa5d985d1fbfb5863de7d92',
    'command-template.json':'3ac795447c10d793d7cc78cce2856b572f9ed08441202592a636174edc04019a',
    'root-request-template.json':'d8bb7531395581960ea97b1a324726fbe2f8263c56c74b45ac696bc8cc58edd8',
    'guard-command-template.json':'9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b',
    'terminal-collection-contract.json':'1c19952e2ee1dd7a1d1e931bcbf02cfbc8cb35268a7e5e05b9d82fedd61f6572'}.items()}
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
def validate_parameters(value):
    need(type(value)is dict and set(value)=={'schema','descriptors',*FALSE},'exact source parameter fields')
    need(value['schema']=='persistent_string_promotion_boundary_driver_v4_source_parameters_v1'and all(value[k]is False for k in FALSE),'inert source parameter scope')
    refs=value['descriptors'];need(type(refs)is dict and set(refs)=={*PATHS,'binding'},'exact source descriptor slots')
    for key,path in PATHS.items():descriptor(refs[key],path)
    descriptor(refs['binding']);need(Path(refs['binding']['path']).parent==E/'persistent-string-promotion-boundary-selection-v8-draft','root-selected binding generation')
    for key,digest in FIXED.items():need(refs[key]['sha256']==digest,'fixed completed descriptor '+key)
    return refs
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
def conserved(old,new,changes):
    a,b=ast.parse(old),ast.parse(new)
    def definitions(tree,raw):return {n.name:(node_key(n),ast.get_source_segment(raw.decode(),n))for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    da,db=definitions(a,old),definitions(b,new)
    need(len(da)==22 and da==db,'all 22 definitions byte and AST identical')
    need([node_key(n)for n in a.body if assignment(n)not in changes]==[node_key(n)for n in b.body if assignment(n)not in changes],'every other module AST node identical')
    selected={assignment(n):n for n in b.body if assignment(n)in changes}
    need(set(selected)==set(changes),'same changed assignment domain')
    for key,value in changes.items():need(node_key(selected[key].value)==node_key(ast.parse(value,mode='eval').body),'exact replacement expression '+key)
    return sorted(da)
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
def validate_metadata(refs,metadata):
    for key,required in (
        ('builder_root',('builder',)),('collector_root',('collector','scan_template')),
        ('preparation_root',('preparation','preparation_template','preparation_contract','builder','builder_root')),
    ):validate_review(metadata[key],{refs[name]['path']:refs[name]['sha256']for name in required})
    validate_review(metadata['writer_root'],{str(WRITER_DIR/'materialize.py'):WRITER_PINS[str(WRITER_DIR/'materialize.py')],refs['builder']['path']:refs['builder']['sha256'],refs['builder_root']['path']:refs['builder_root']['sha256']})
    selection=metadata['selection_root'];need(selection['issuer']=='root'and selection['binding']==refs['binding'],'root-reviewed exact binding')
    need(selection['proof_acceptance']is selection['full_port_complete']is False,'selection not proof authority')
    for key,count in (('post_disposition_command_jobs',7),('declared_worker_groups',467),('declared_control_pids',42)):
        need(type(selection[key])is int and selection[key]==count,'root support-history census '+key)
    binding=metadata['binding'];need(binding['proof_acceptance']is binding['full_port_complete']is False,'binding scope')
    need(type(binding['post_disposition_jobs'])is list and len(binding['post_disposition_jobs'])==7,'seven retained jobs including null-session job')
    need([job['session_id']for job in binding['post_disposition_jobs']]==[72360,87689,35992,None,46479,73700,64642],'exact historical job order with genuine null')
    contract=metadata['preparation_acceptance_contract']
    need(contract['schema']=='persistent_string_promotion_boundary_preparation_root_acceptance_source_contract_v2'and contract['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','unchanged preparation acceptance contract schema')
    need(contract['future_record_path']==str(PREPARATION_ACCEPTANCE)and contract['history_path']==str(DEST/'post-disposition-history.json')and contract['preparation_result_path']==str(DEST/'preparation-result.json')and contract['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v8/tool-terminal-collection.json'),'exact new capture acceptance contract paths')
def render(value,baselines,metadata):
    refs=validate_parameters(value);validate_metadata(refs,metadata)
    old=baselines['review.py'];sources,controls=initial_tables(old)
    for key in ('builder','collector','scan_template','preparation','preparation_template','preparation_contract','preparation_acceptance_contract'):
        sources[key]=(Path(refs[key]['path']),refs[key]['sha256'])
    del controls[str(C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json')]
    del controls[str(C/'persistent-string-promotion-final-absence-root-source-review-v4.json')]
    controls.update({refs[key]['path']:refs[key]['sha256']for key in ('builder_root','collector_root')})
    changes={'HERE':repr_path(H),'CAPSULE':repr_path(CAPSULE),'ROOT_REVIEW':repr_path(ROOT_REVIEW),'OUT':repr_path(OUT),
        'GATE':repr_path(DEST/'root-one-shot-gate.json'),'SOURCES':'{'+',\n'.join(repr(key)+':('+repr_path(path)+','+repr(digest)+')'for key,(path,digest)in sources.items())+'}',
        'REQUIRED_CONTROL_PINS':repr(controls),'ROOT_PREPARATION_ACCEPTANCE':repr_path(PREPARATION_ACCEPTANCE)}
    need(len(changes)==8,'only eight driver module assignments')
    new=rewrite(old,changes);names=conserved(old,new,changes);compile(new,'<inert boundary driver V4>','exec',dont_inherit=True,optimize=0)
    source_ref=ref(H/'review.py',sha(new))
    command=copy.deepcopy(json.loads(baselines['command-template.json']))
    need(len(command['argv'])==9 and command['argv'][5]==str(OLD/'review.py')and command['argv'][6]==command['argv'][7]==BASELINES['review.py']and command['argv'][8]is None,'exact old nine-argument command')
    command['argv'][5:8]=[source_ref['path'],source_ref['sha256'],source_ref['sha256']];command['capsule_path']=str(CAPSULE)
    capsule=copy.deepcopy(json.loads(baselines['capsule-template.json']))
    capsule.update(source=source_ref,root_source_review=ref(ROOT_REVIEW,None),original_binding=refs['binding'],
        original_preparation=ref(DEST/'preparation-result.json',None),
        preparation_collection=ref(E/'persistent-string-promotion-boundary-preparation-root-launch-v8/tool-terminal-collection.json',None),
        preparation_outcome=ref(E/'persistent-string-promotion-boundary-preparation-v8/outcome.json',None),
        scan_activation=ref(C/'persistent-string-promotion-final-absence-root-disposition-v6.json',None),
        scan_collection=ref(E/'persistent-string-promotion-final-absence-root-launch-v6/tool-terminal-collection.json',None),
        scan_outcome=ref(E/'persistent-string-promotion-final-absence-v6/outcome.json',None),
        scan_raw=ref(E/'persistent-string-promotion-final-absence-v6/raw-scan.json',None),
        final_absence=ref(E/'persistent-string-promotion-final-absence-v6/root-one-shot-absence.json',None))
    need(len(capsule)==20 and capsule['recorded_utc']is None and capsule['input_refs']=={}and all(capsule[key]is False for key in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete')),'inert unchanged capsule frame')
    terminal=copy.deepcopy(json.loads(baselines['terminal-collection-contract.json']))
    terminal['collection_path']=str(ROOT_LAUNCH/'tool-terminal-collection.json');terminal['outcome_path']=str(OUT/'outcome.json')
    need(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'],'full actual timestamped poll wrappers remain required')
    writer_context=metadata['writer_root']['checked_files'];fixed_writer={**WRITER_PINS,refs['writer_root']['path']:refs['writer_root']['sha256']}
    closure={'schema':'persistent_string_promotion_final_boundary_review_writer_closure_requirements_v1','source_only':True,
        'required_writer_root_source_review':refs['writer_root'],'required_writer_root_source_review_path':refs['writer_root']['path'],'required_writer_root_source_review_sha256':refs['writer_root']['sha256'],
        'fixed_source_control_pins':fixed_writer,'required_writer_root_checked_files':writer_context,'root_source_context_entries':len(writer_context),'source_context_entries_rehashed':0,
        'root_driver_source_clearance_obligation':'Include every fixed writer descriptor, writer root review and complete checked_files map in the root driver clearance; unchanged source_clearance requires this entire map in the future capsule.',
        'cycle_boundary':'Actual writer request, issuance, gate, boundary terminal acceptance and peer outputs/collections remain outside the input map.',
        'runtime_enforcement':'Unchanged driver source_clearance and writer derive_final_map.', 'actual_records_read':False,**FALSE}
    conservation={'schema':'persistent_string_promotion_boundary_driver_v4_source_conservation_v1','baseline':ref(OLD/'review.py',BASELINES['review.py']),
        'source':source_ref,'changed_assignments':sorted(changes),'unchanged_definitions':names,'all22_definitions_byte_identical':True,'other_module_AST_identical':True,
        'source_dependencies':{str(p):d for p,d in sources.values()},'historical_control_pins_preserved':{p:d for p,d in controls.items()if p not in (refs['builder_root']['path'],refs['collector_root']['path'])},
        'actual_payloads_read_or_prepare_capture_scan_gate_called':False,**FALSE}
    files={'review.py':new,'command-template.json':encode(command),'capsule-template.json':encode(capsule),'terminal-collection-contract.json':encode(terminal),
        'writer-closure-requirements.json':encode(closure),'conservation.json':encode(conservation)}
    contract={'schema':'persistent_string_promotion_final_boundary_review_source_contract_v4','source':source_ref,
        'templates':{name:ref(H/name,sha(raw))for name,raw in files.items()if name.endswith('template.json')or name=='terminal-collection-contract.json'},
        'fixed_source_dependencies':conservation['source_dependencies'],'source_clearances':{key:refs[key]for key in ('builder_root','collector_root','preparation_root','writer_root','selection_root')},
        'original_binding':refs['binding'],'support_history_job_count':7,'support_history_leader_count':467,'support_history_control_count':42,
        'actual_prepared_history_hash':None,'actual_capture_acceptance_hash':None,'actual_capsule_hash':None,
        'history_rule':'Every seven-job record and complete leader/control/session vector is rederived by full MAT6.prepare from new actual preparation and compared byte-for-byte. No prepared-history hash is inferred from root support history.',
        'scope':'Exactly eight module assignment changes; all22 definitions and strict physical/terminal/freshness/resource/frame/cycle checks preserved. Source-only generator; runtime authority remains separate.',**FALSE}
    files['CONTRACT.json']=encode(contract)
    return files,conservation
def repr_path(path):return 'Path('+repr(str(path))+')'
def source_read(path,digest):
    path=Path(path);s=path.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and path.resolve(strict=True)==path and 0<s.st_size<=64*2**20,'finite canonical source metadata')
    raw=path.read_bytes();need(sha(raw)==digest,'exact pinned source metadata');return raw
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--parameters-path',required=True);parser.add_argument('--parameters-sha256',required=True);args=parser.parse_args()
    parameter_ref=descriptor(ref(args.parameters_path,args.parameters_sha256));need(Path(parameter_ref['path']).parent==GENERATOR_H,'owned completed parameter file')
    raw=source_read(parameter_ref['path'],parameter_ref['sha256']);value=json.loads(raw);refs=validate_parameters(value)
    baselines={name:source_read(OLD/name,digest)for name,digest in BASELINES.items()}
    metadata={}
    for key,descriptor_ref in refs.items():
        raw=source_read(descriptor_ref['path'],descriptor_ref['sha256'])
        if key.endswith('_root')or key in ('binding','preparation_acceptance_contract'):metadata[key]=json.loads(raw)
    original_sources,_=initial_tables(baselines['review.py'])
    for key,(path,digest)in original_sources.items():
        if key not in ('builder','collector','scan_template','preparation','preparation_template','preparation_contract','preparation_acceptance_contract'):source_read(path,digest)
    for path,digest in WRITER_PINS.items():source_read(path,digest)
    files,conservation=render(value,baselines,metadata)
    generation={'schema':'persistent_string_promotion_final_boundary_review_source_generation_v4','parameters':parameter_ref,
        'generator':ref(Path(__file__).resolve(),sha(Path(__file__).read_bytes())),'files':{str(H/name):sha(raw)for name,raw in files.items()},
        'source':conservation['source'],'source_descriptors':refs,'runtime_referenced_maps_followed':False,'actual_runtime_operations':False,**FALSE}
    files['source-generation.json']=encode(generation)
    for name in files:need(not(H/name).exists()and not(H/name).is_symlink(),'exclusive source candidate output '+name)
    for name,raw in files.items():(H/name).open('xb').write(raw)
    print(json.dumps({'source':conservation['source'],'files':generation['files'],'generation':ref(H/'source-generation.json',sha(files['source-generation.json'])),**FALSE},sort_keys=True))
if __name__=='__main__':main()
