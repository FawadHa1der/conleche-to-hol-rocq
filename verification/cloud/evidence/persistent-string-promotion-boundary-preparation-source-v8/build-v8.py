"""Additive capture V8 source generator. Pending descriptors refuse before target reads."""
import argparse,ast,copy,datetime,hashlib,json,math,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v8';OLD=E/'persistent-string-promotion-boundary-preparation-source-v7'
SELF=H/'prepare.py';ATTEMPT=E/'persistent-string-promotion-boundary-preparation-v9';DEST=E/'persistent-string-promotion-boundary-bindings-v7'
REQUEST=C/'persistent-string-promotion-boundary-preparation-root-disposition-v9.json';RUNNER_REVIEW=C/'persistent-string-promotion-boundary-preparation-root-source-review-v8.json'
BINDING=E/'persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json';SELECTED_HISTORY=BINDING.parent/'history-selection.json'
MATERIALIZER=E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py';MATERIALIZER_REVIEW=C/'persistent-string-promotion-boundary-builder-root-source-review-v7.json'
COLLECTION=E/'persistent-string-promotion-boundary-preparation-root-launch-v9/tool-terminal-collection.json';MAX_FILES=16384;MAX_TOTAL=2*2**30
BASELINES={'prepare.py': '61d251bc8c7685ecfab5a0efe8c26fa43b6d9a83673106f14e798f3121b71ee0', 'command-template.json': '6748024a83b17f7fccebdc89d79cfa5213f0f47eedc553d3b92e40f631581f4c', 'root-request-template.json': '51a5b2af2cdce577421ce5889b944eb6dd524ef163037c08391f11b52eac3cb6', 'terminal-collection-contract.json': '538c2863544a3ba505156386e96eebd423a8e5de88a79e5373f7d41f6ae51e8d'}
def need(value, message):
    if not value:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(value):
        raise ValueError('nonfinite JSON constant')
    def floating(value):
        result = float(value)
        need(math.isfinite(result), 'nonfinite JSON float')
        return result
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_constant=reject, parse_float=floating)

def sha(value):
    need(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'concrete full SHA256 required')
    return value

def descriptor(value, path=None):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'exact descriptor fields')
    p = value['path']
    need(type(p) is str and p.startswith('/') and str(Path(p)) == p
         and '\x00' not in p and '\\' not in p
         and all(part not in ('', '.', '..', '.env') and not part.endswith('.env')
                 for part in p[1:].split('/')), 'canonical explicit descriptor path')
    if path is not None:
        need(p == str(path), 'exact fixed descriptor path')
    sha(value['sha256'])
    return value

def no_authority(value, fields=('execution_authorization', 'proof_acceptance', 'full_port_complete')):
    for field in fields:
        need(value.get(field) is False, 'no authority: ' + field)

def time(value):
    need(type(value) is str, 'UTC timestamp text')
    result = datetime.datetime.fromisoformat(value)
    need(result.utcoffset() == datetime.timedelta(0), 'UTC timestamp offset')
    return result

def set_constants(source, values):
    raw = source.encode()
    lines = raw.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    changes = []
    for node in ast.parse(source).body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id in values):
            changes.append((offsets[node.lineno - 1] + node.col_offset,
                            offsets[node.end_lineno - 1] + node.end_col_offset, node.targets[0].id))
    need(len(changes) == len(values) and {name for _, _, name in changes} == set(values), 'unique replacement assignments')
    for first, last, name in sorted(changes, reverse=True):
        raw = raw[:first] + (name + ' = ' + values[name]).encode() + raw[last:]
    result = raw.decode()
    selected = {node.targets[0].id: node for node in ast.parse(result).body
                if isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id in values}
    need(set(selected) == set(values), 'replacement assignment census')
    for name, node in selected.items():
        need(ast.dump(node.value, include_attributes=False)
             == ast.dump(ast.parse(values[name], mode='eval').body, include_attributes=False), 'exact replacement AST')
    return result

PARAMETER_FIELDS=set('schema binding selected_history selection_root_review selection_peer_review selection_root_review_schema materializer materializer_root_review expected_input_count expected_input_bytes expected_job_count expected_leader_count expected_control_count post_disposition_sessions execution_authorization proof_acceptance full_port_complete'.split())
BINDING_FIELDS=set('schema issuer recorded_utc input_refs auditor_bundle post_disposition_jobs all_jobs_since_disposition_listed all_command_receipts_listed all_known_control_pids preservation_session verification_session preservation_manifest verification_result parts_manifest archive_representation proof_acceptance full_port_complete'.split())
def validate_parameters(p):
    need(type(p) is dict and set(p)==PARAMETER_FIELDS,'exact V8 parameter fields')
    need(p['schema']=='persistent_string_promotion_capture_v8_source_parameters_v1','V8 parameter schema')
    no_authority(p)
    for key,path in (('binding',BINDING),('selected_history',SELECTED_HISTORY),('materializer',MATERIALIZER),('materializer_root_review',MATERIALIZER_REVIEW)):
        descriptor(p[key],path)
    for key,prefix in (('selection_root_review','persistent-string-promotion-boundary-selection-root-draft-review-v'),('selection_peer_review','persistent-string-promotion-boundary-selection-independent-review-v')):
        descriptor(p[key]);q=Path(p[key]['path'])
        need(q.parent==C and re.fullmatch(re.escape(prefix)+r'[1-9][0-9]*\.json',q.name),'exact role-specific future review descriptor')
    need(type(p['selection_root_review_schema']) is str and re.fullmatch(r'persistent_string_promotion_boundary_selection_root_draft_review_v[1-9][0-9]*',p['selection_root_review_schema']),'concrete future selection review schema')
    need(type(p['expected_input_count']) is int and 0<p['expected_input_count']<MAX_FILES,'selected count leaves one slot for generated history')
    need(type(p['expected_input_bytes']) is int and 0<p['expected_input_bytes']<=MAX_TOTAL,'unchanged total byte cap')
    for key,count in (('expected_job_count',11),('expected_leader_count',585),('expected_control_count',59)):
        need(type(p[key]) is int and p[key]==count,'concrete reviewed V12 '+key)
    sessions=p['post_disposition_sessions']
    need(type(sessions) is list and sessions and all(type(x) is int and x>0 for x in sessions) and sessions==sorted(set(sessions)),'concrete sorted unique positive session vector')
    return p
def validate_metadata(p,binding,selection,materializer,history):
    validate_parameters(p)
    need(type(binding) is dict and set(binding)==BINDING_FIELDS,'exact 17-field root binding')
    need(binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1' and binding['issuer']=='root','conserved root binding protocol')
    no_authority(binding,('proof_acceptance','full_port_complete'))
    pins=binding['input_refs']
    need(type(pins) is dict and len(pins)==p['expected_input_count'],'complete declared input count')
    for path,h in pins.items():descriptor({'path':path,'sha256':h})
    need(selection['schema']==p['selection_root_review_schema'] and selection['issuer']=='root','concrete root selection clearance schema')
    need(selection['binding']==p['binding'] and selection['independent_review']==p['selection_peer_review'],'exact selected binding and peer review')
    for key,want in [('input_count',p['expected_input_count']),('total_input_bytes_stat_only',p['expected_input_bytes']),('post_disposition_command_jobs',p['expected_job_count']),('declared_worker_groups',p['expected_leader_count']),('declared_control_pids',p['expected_control_count'])]:
        need(type(selection[key]) is int and selection[key]==want,'reviewed exact '+key)
    need(selection['all_writers_must_be_quiescent_during_physical_capture'] is True,'capture quiescence required')
    no_authority(selection,('actual_complete_closure_verified','all_original_payloads_reread','actual_full_preparation_accepted','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    need(materializer['schema']=='persistent_string_promotion_boundary_builder_root_source_review_v7' and materializer['issuer']=='root' and materializer['source_review_passed'] is True and materializer['blocking_findings']==[],'MAT7 root source clearance')
    need(materializer['source']==p['materializer'] and materializer['checked_files'].get(str(MATERIALIZER))==p['materializer']['sha256'],'exact MAT7 final source')
    need(materializer['output_generation']==DEST.name,'MAT7 exact output generation')
    no_authority(materializer,('execution_authorization','actual_full_preparation_accepted','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    need(time(materializer['recorded_utc'])<=time(binding['recorded_utc'])<=time(selection['recorded_utc']),'selection follows final MAT7 clearance')
    need(history['binding']==p['binding'] and history['jobs']==binding['post_disposition_jobs'] and len(history['jobs'])==p['expected_job_count'],'complete selected eleven-job history')
    need(type(history['leaders']) is list and len(history['leaders'])==p['expected_leader_count'],'complete selected585 leader vector')
    need(type(history['control_pids']) is list and history['control_pids']==sorted(binding['all_known_control_pids']) and len(history['control_pids'])==p['expected_control_count'],'complete selected59 controls')
    need(all(type(j) is dict and 'session_id' in j and (j['session_id'] is None or type(j['session_id']) is int and j['session_id']>0) for j in history['jobs']),'primitive sessions retain null jobs')
    sessions=sorted({j['session_id'] for j in history['jobs'] if j['session_id'] is not None})
    need(sessions==history['post_disposition_sessions']==p['post_disposition_sessions'],'complete sessions derived from exact jobs')
    no_authority(history,('proof_acceptance','full_port_complete'))
def replacements(p):
    validate_parameters(p)
    return {'SELF':repr_path(SELF),'ATTEMPT':repr_path(ATTEMPT),'DEST':repr_path(DEST),'REQUEST':repr_path(REQUEST),'RUNNER_REVIEW':repr_path(RUNNER_REVIEW),'BINDING':repr_path(BINDING),'BINDING_SHA':repr(p['binding']['sha256']),'MATERIALIZER':repr_path(MATERIALIZER),'MATERIALIZER_SHA':repr(p['materializer']['sha256']),'MATERIALIZER_REVIEW':repr_path(MATERIALIZER_REVIEW),'MATERIALIZER_REVIEW_SHA':repr(p['materializer_root_review']['sha256']),'MAX_FILES':repr(MAX_FILES),'EXPECTED_FILES':repr(p['expected_input_count']),'EXPECTED_BYTES':repr(p['expected_input_bytes'])}
def repr_path(p):
    return "Path("+repr(str(p))+")"
def generate_source(source,p):
    need(digest(source.encode())==BASELINES['prepare.py'],'exact frozen captureV7 source')
    values=replacements(p);need(len(values)==14,'exact fourteen assignment changes')
    result=set_constants(source,values);before=ast.parse(source);after=ast.parse(result)
    def defs(t,s):return {n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(s,n)) for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    names=defs(before,source)
    need(names==defs(after,result) and len(names)==25,'all25 runtime definitions byte and AST identical')
    def rest(t):return [ast.dump(n,include_attributes=False) for n in t.body if not(isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in values)]
    need(rest(before)==rest(after),'all other runtime AST unchanged')
    return result,{'schema':'persistent_string_promotion_capture_v8_source_conservation_v1','baseline':{'path':str(OLD/'prepare.py'),'sha256':BASELINES['prepare.py']},'changed_assignments':list(values),'unchanged_functions_and_class':list(names),'all_function_and_class_bytes_unchanged':True,'all_other_module_AST_unchanged':True,'file_count_cap_before':8192,'file_count_cap_after':MAX_FILES,'leaf_byte_cap_unchanged':256*2**20,'total_byte_cap_unchanged':MAX_TOTAL,'historical_preflight_diagnostic_literal_unchanged':True,'binding_payload_or_runtime_inputs_opened':False,'actual_prepare_or_capture_executed':False,'proof_acceptance':False,'full_port_complete':False}
def derive_templates(source_ref,p,command,request,terminal):
    validate_parameters(p);command,request,terminal=copy.deepcopy((command,request,terminal))
    need(len(command['argv'])==9 and command['argv'][8] is None,'nine-argument inert source handoff')
    no_authority(command);command['argv'][5:8]=[source_ref['path'],source_ref['sha256'],source_ref['sha256']];command['root_request_path']=str(REQUEST)
    need(all(command[k] is None for k in ('actual_command_request','actual_root_request','actual_tool_terminal_collection')),'unissued command')
    request.update(source=source_ref,binding=p['binding'],materializer=p['materializer'],materializer_root_source_review=p['materializer_root_review'],runner_root_source_review={'path':str(RUNNER_REVIEW),'sha256':None})
    need(request['issued_utc'] is None,'unissued request');no_authority(request,('proof_acceptance','full_port_complete'))
    terminal['collection_path']=str(COLLECTION);terminal['outcome_path']=str(ATTEMPT/'outcome.json')
    need(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'],'full timed poll wrapper contract');no_authority(terminal)
    return command,request,terminal
def bounded_read(value,reads):
    descriptor(value);p=Path(value['path'])
    need(p.is_relative_to(C) and p.resolve(strict=True)==p and p.stat().st_size<=16*2**20,'bounded canonical source/JSON metadata before read')
    raw=p.read_bytes();need(digest(raw)==value['sha256'],'exact source/metadata SHA');reads.append(value);return raw
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--parameters-path',required=True);parser.add_argument('--parameters-sha256',required=True);args=parser.parse_args()
    parameter_ref=descriptor({'path':args.parameters_path,'sha256':args.parameters_sha256})
    need(Path(parameter_ref['path']).parent==H,'parameters belong to owned source packet')
    reads=[];p=strict_json(bounded_read(parameter_ref,reads));validate_parameters(p)
    binding,selection,materializer,history=[strict_json(bounded_read(p[k],reads)) for k in ('binding','selection_root_review','materializer_root_review','selected_history')]
    validate_metadata(p,binding,selection,materializer,history)
    ast.parse(bounded_read(p['materializer'],reads))
    baseline={name:bounded_read({'path':str(OLD/name),'sha256':h},reads) for name,h in BASELINES.items()}
    source,conservation=generate_source(baseline['prepare.py'].decode(),p);source_ref={'path':str(SELF),'sha256':digest(source.encode())}
    command,request,terminal=derive_templates(source_ref,p,*[strict_json(baseline[n]) for n in ('command-template.json','root-request-template.json','terminal-collection-contract.json')])
    payloads={'prepare.py':source.encode(),'command-template.json':encode(command),'root-request-template.json':encode(request),'terminal-collection-contract.json':encode(terminal),'conservation.json':encode(conservation),'source-metadata-reads.json':encode(reads)}
    refs={n:{'path':str(H/n),'sha256':digest(b)} for n,b in payloads.items()}
    result={'schema':'persistent_string_promotion_capture_v8_source_generation_v1','parameters':parameter_ref,'source':source_ref,'command_template':refs['command-template.json'],'root_request_template':refs['root-request-template.json'],'terminal_contract':refs['terminal-collection-contract.json'],'conservation':refs['conservation.json'],'metadata_reads':refs['source-metadata-reads.json'],'binding':p['binding'],'selected_history':p['selected_history'],'selection_root_review':p['selection_root_review'],'selection_peer_review':p['selection_peer_review'],'selection_review_is_generation_evidence_not_runtime_request_field':True,'expected_input_count':p['expected_input_count'],'expected_input_bytes':p['expected_input_bytes'],'materializer':p['materializer'],'materializer_root_source_review':p['materializer_root_review'],'runtime_history_schema':'persistent_string_promotion_post_disposition_history_v12','actual_prepare_or_capture_executed':False,'binding_input_payloads_opened':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    payloads['source-generation.json']=encode(result)
    for n in payloads:need(not(H/n).exists() and not(H/n).is_symlink(),'exclusive source output')
    for n,b in payloads.items():
        with(H/n).open('xb') as f:f.write(b)
    print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
