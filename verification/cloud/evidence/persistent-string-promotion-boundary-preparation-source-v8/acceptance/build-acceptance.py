"""Additive acceptance companion generator; runtime helper remains unissued."""
import argparse,ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
CAPTURE_SOURCE=E/'persistent-string-promotion-boundary-preparation-source-v8';H=CAPTURE_SOURCE/'acceptance'
BASELINE=E/'persistent-string-promotion-boundary-preparation-source-v7/acceptance/confirm-preparation.candidate.py';BASELINE_SHA='fcc76bb7065e2d6f5b2b5d9628e493dfe0d6fb07449d91262ec40ccedebd6627'
BINDING=E/'persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json';SELECTED_HISTORY=BINDING.parent/'history-selection.json'
CONTRACT=E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json';CONTRACT_SHA='c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231'
def need(value, message):
    if not value:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()

def descriptor(value, path=None):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'exact descriptor fields')
    p = value['path']
    need(type(p) is str and p.startswith('/') and str(Path(p)) == p
         and '\x00' not in p and '\\' not in p
         and all(x not in ('', '.', '..', '.env') and not x.endswith('.env')
                 for x in p[1:].split('/')), 'canonical explicit path')
    if path is not None:
        need(p == str(path), 'exact fixed descriptor path')
    need(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}', value['sha256']), 'concrete full SHA256')
    return value

FIELDS=set('schema command_template terminal_contract binding selected_history acceptance_contract input_count input_bytes job_count post_disposition_sessions leader_count control_count actual_root_request actual_tool_terminal_collection actual_outcome execution_authorization proof_acceptance full_port_complete'.split())
OLD_SESSIONS=[35992,46479,64642,72360,73700,87689]
def validate_parameters(p):
    need(type(p) is dict and set(p)==FIELDS,'exact acceptance V8 parameters')
    need(p['schema']=='persistent_string_promotion_capture_v8_acceptance_parameters_v1','acceptance V8 schema')
    for k in ('execution_authorization','proof_acceptance','full_port_complete'):need(p[k] is False,'inert acceptance parameters')
    for k in ('actual_root_request','actual_tool_terminal_collection','actual_outcome'):need(p[k] is None,'actual artifacts remain unissued')
    for k,path in (('command_template',CAPTURE_SOURCE/'command-template.json'),('terminal_contract',CAPTURE_SOURCE/'terminal-collection-contract.json'),('binding',BINDING),('selected_history',SELECTED_HISTORY),('acceptance_contract',CONTRACT)):descriptor(p[k],path)
    need(p['acceptance_contract']['sha256']==CONTRACT_SHA,'exact additive acceptance contract')
    need(type(p['input_count']) is int and 0<p['input_count']<16384,'original count leaves one generated history slot')
    need(type(p['input_bytes']) is int and 0<p['input_bytes']<=2*2**30,'unchanged2GiB total cap')
    for k,w in (('job_count',11),('leader_count',585),('control_count',59)):need(type(p[k]) is int and p[k]==w,'selected V12 '+k)
    s=p['post_disposition_sessions'];need(type(s) is list and s and all(type(x) is int and x>0 for x in s) and s==sorted(set(s)),'concrete complete sorted session vector')
    return p
def replacements(p):
    validate_parameters(p)
    return {
      'persistent-string-promotion-boundary-preparation-root-launch-v8':'persistent-string-promotion-boundary-preparation-root-launch-v9',
      'persistent-string-promotion-boundary-preparation-v8':'persistent-string-promotion-boundary-preparation-v9',
      'persistent-string-promotion-boundary-preparation-source-v7':'persistent-string-promotion-boundary-preparation-source-v8',
      'persistent-string-promotion-boundary-bindings-v6':'persistent-string-promotion-boundary-bindings-v7',
      'persistent-string-promotion-boundary-preparation-root-disposition-v8.json':'persistent-string-promotion-boundary-preparation-root-disposition-v9.json',
      'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json':'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json',
      '6748024a83b17f7fccebdc89d79cfa5213f0f47eedc553d3b92e40f631581f4c':p['command_template']['sha256'],
      '538c2863544a3ba505156386e96eebd423a8e5de88a79e5373f7d41f6ae51e8d':p['terminal_contract']['sha256'],
      'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json':str(BINDING.relative_to(E)),
      '901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac':p['binding']['sha256'],
      'persistent-string-promotion-boundary-selection-v8-draft/history-selection.json':str(SELECTED_HISTORY.relative_to(E)),
      '999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3':p['selected_history']['sha256'],
      'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json':CONTRACT.name,
      '1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d':CONTRACT_SHA,
      7719:p['input_count'],1666193488:p['input_bytes'],7720:p['input_count']+1,467:p['leader_count'],42:p['control_count']}
def generate_source(source,p):
    need(digest(source.encode())==BASELINE_SHA,'exact frozen acceptance baseline')
    values=replacements(p);before=ast.parse(source);raw=source.encode();offsets=[0]
    for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
    changes=[];hits={k:0 for k in values};session_hits=0
    for node in ast.walk(before):
        if isinstance(node,ast.Constant) and type(node.value) in (str,int) and node.value in values:
            hits[node.value]+=1;changes.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,repr(values[node.value]),repr(node.value),node.lineno))
        elif isinstance(node,ast.List) and all(isinstance(x,ast.Constant) and type(x.value) is int for x in node.elts) and [x.value for x in node.elts]==OLD_SESSIONS:
            session_hits+=1;changes.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,repr(p['post_disposition_sessions']),'complete historical session vector',node.lineno))
    expected={k:(4 if k in (7719,1666193488) else 2 if k=='persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json' else 1) for k in values}
    need(hits==expected and session_hits==1,'closed baseline literal and complete-session census')
    for a,b,s,_,_ in sorted(changes,reverse=True):raw=raw[:a]+s.encode()+raw[b:]
    result=raw.decode();after=ast.parse(result)
    class Expected(ast.NodeTransformer):
        def visit_List(self,node):
            if all(isinstance(x,ast.Constant) and type(x.value) is int for x in node.elts) and [x.value for x in node.elts]==OLD_SESSIONS:return ast.parse(repr(p['post_disposition_sessions']),mode='eval').body
            return self.generic_visit(node)
        def visit_Constant(self,node):
            if type(node.value) in (str,int) and node.value in values:node.value=values[node.value]
            return node
    need(ast.dump(Expected().visit(copy.deepcopy(before)),include_attributes=False)==ast.dump(after,include_attributes=False),'only exact generation/count/session AST changes')
    def defs(t,s):return {n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(s,n)) for n in t.body if isinstance(n,ast.FunctionDef)}
    names=defs(before,source);need(names==defs(after,result) and len(names)==4,'all four helper definitions byte-identical')
    conservation={'schema':'persistent_string_promotion_capture_v8_acceptance_conservation_v1','baseline':{'path':str(BASELINE),'sha256':BASELINE_SHA},'unchanged_functions':list(names),'function_bytes_and_AST_unchanged':True,'literal_replacements':[{'baseline_literal':label,'line':line,'replacement_expression':s} for _,_,s,label,line in sorted(changes)],'replacement_count':len(changes),'complete_session_vector_replaced_once':True,'strict_terminal_journal_identity_and_chronology_checks_unchanged':True,'all_other_AST_unchanged':True,'actual_capture_or_acceptance_executed':False,'proof_acceptance':False,'full_port_complete':False}
    return result,conservation
def validate_metadata(p,command,terminal,binding,history,contract):
    validate_parameters(p)
    need(command['schema']=='persistent_string_promotion_boundary_preparation_command_template_v1' and len(command['argv'])==9 and command['argv'][8] is None and command['argv'][5]==str(CAPTURE_SOURCE/'prepare.py') and command['argv'][6]==command['argv'][7],'exact inert capture handoff')
    for k in ('actual_command_request','actual_root_request','actual_tool_terminal_collection'):need(command[k] is None,'command unissued')
    need(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'] and terminal['collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v9/tool-terminal-collection.json'),'exact complete terminal contract')
    need(binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1' and len(binding['input_refs'])==p['input_count'],'binding count')
    need(history['binding']==p['binding'] and history['jobs']==binding['post_disposition_jobs'] and len(history['jobs'])==p['job_count'],'complete selected eleven jobs')
    need(type(history['leaders']) is list and len(history['leaders'])==p['leader_count'],'complete selected585 leaders')
    need(type(history['control_pids']) is list and history['control_pids']==sorted(binding['all_known_control_pids']) and len(history['control_pids'])==p['control_count'],'complete selected59 controls')
    need(all(type(j) is dict and 'session_id' in j and (j['session_id'] is None or type(j['session_id']) is int and j['session_id']>0) for j in history['jobs']),'primitive sessions including null jobs')
    need(sorted({j['session_id'] for j in history['jobs'] if j['session_id'] is not None})==history['post_disposition_sessions']==p['post_disposition_sessions'],'complete sessions derived from jobs')
    need(contract['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2' and contract['future_record_path']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'),'same24-field actual acceptance schema and fresh path')
    need(len(contract['exact_fields'])==24 and contract['history_path']==str(E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json') and contract['preparation_result_path']==str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json') and contract['tool_terminal_collection_path']==terminal['collection_path'],'contract generation paths exact')
    for value in (command,terminal,binding,history,contract):need(value['proof_acceptance'] is False and value['full_port_complete'] is False,'no proof authority')
def bounded_read(value,reads):
    descriptor(value);p=Path(value['path'])
    need(p.is_relative_to(C) and p.resolve(strict=True)==p and p.stat().st_size<=16*2**20,'bounded repository source/metadata before read')
    raw=p.read_bytes();need(digest(raw)==value['sha256'],'exact source/metadata pin');reads.append(value);return raw
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--parameters-path',required=True);parser.add_argument('--parameters-sha256',required=True);args=parser.parse_args()
    parameter_ref=descriptor({'path':args.parameters_path,'sha256':args.parameters_sha256});need(Path(parameter_ref['path']).parent==H,'owned parameters')
    reads=[];p=json.loads(bounded_read(parameter_ref,reads));validate_parameters(p)
    command,terminal,binding,history,contract=[json.loads(bounded_read(p[k],reads)) for k in ('command_template','terminal_contract','binding','selected_history','acceptance_contract')]
    validate_metadata(p,command,terminal,binding,history,contract)
    source=bounded_read({'path':str(BASELINE),'sha256':BASELINE_SHA},reads).decode();generated,conservation=generate_source(source,p)
    payloads={'confirm-preparation.candidate.py':generated.encode(),'conservation.json':encode(conservation),'source-metadata-reads.json':encode(reads)}
    refs={n:{'path':str(H/n),'sha256':digest(b)} for n,b in payloads.items()}
    result={'schema':'persistent_string_promotion_capture_v8_acceptance_source_generation_v1','parameters':parameter_ref,'candidate':refs['confirm-preparation.candidate.py'],'future_helper_path':str(E/'persistent-string-promotion-boundary-preparation-root-launch-v9/confirm-preparation.py'),'conservation':refs['conservation.json'],'source_metadata_reads':refs['source-metadata-reads.json'],'contract':p['acceptance_contract'],'runtime_history_schema':'persistent_string_promotion_post_disposition_history_v12','actual_capture_or_acceptance_executed':False,'actual_artifacts_read':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    payloads['source-generation.json']=encode(result)
    for n in payloads:need(not(H/n).exists() and not(H/n).is_symlink(),'exclusive acceptance source output')
    for n,b in payloads.items():
        with(H/n).open('xb') as f:f.write(b)
    print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
