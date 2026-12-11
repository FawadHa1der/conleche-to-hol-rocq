"""Derive a held capture request issuer from authenticated source metadata only."""
import ast,copy,hashlib,json,sys
from pathlib import Path
R='/workspace/conleche-to-hol-rocq';C=R+'/verification/cloud';E=C+'/evidence'
D=E+'/persistent-string-promotion-boundary-selection-v10-draft'
O=Path(__file__).parent
ROOT_LAUNCH=E+'/persistent-string-promotion-boundary-preparation-root-launch-v10'
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
FIXED={
 'adapter':{'path':E+'/persistent-string-promotion-v13-control-adapter-source-v1/build.draft02.py','sha256':'ff6c53226d00b23c3c18f869cbead411806bdf81ba8b0980227d07e01b577f87'},
 'adapter_root':{'path':C+'/persistent-string-promotion-v13-control-adapter-root-source-review-v1.json','sha256':'fe225fd04e2aca219b1ab996977d5c70f2650ccc602f924aa4da2925857d29e6'},
 'adapter_peer':{'path':E+'/persistent-string-promotion-v13-control-adapter-independent-v1/final-review.json','sha256':'c1e01451adce17fd32015bd49792ccc099aef81e5a50cca2188a461d1cb5c745'},
 'baseline':{'path':E+'/persistent-string-promotion-boundary-preparation-root-launch-v9/issue-request.py','sha256':'5bc926feb64d76445a38d0082517018ef13667e0954d19d78ef9580e2f17be34'},
 'proposal':{'path':E+'/persistent-string-promotion-v13-root-path-proposal-v1/paths.json','sha256':'bd36b9ea0041cd2ceedac014f20bec0a0d1c0337fd6606e57f6b4eb1ccc58f86'},
 'old_command':{'path':E+'/persistent-string-promotion-boundary-preparation-source-v8/command-template.json','sha256':'4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2'},
 'generation':{'path':D+'/capture-packet-generation-v1/source-generation.json','sha256':'908680e5e0aa73e14fb7458566af2844f861f7a30def833fef4823223e2864ff'},
 'capture_root':{'path':C+'/persistent-string-promotion-boundary-preparation-root-source-review-v9.json','sha256':'5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b'},
 'capture_peer':{'path':D+'/capture-concrete-independent-v1/review.json','sha256':'633c4cf6ea213d9dfbe5f26c2c413aad771fa4d2505b8be05aeba6993a67f5cb'},
}
def need(value,label):
 if not value:raise ValueError(label)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def derive(metadata):
 need(type(metadata)is dict and all(type(p)is str and type(b)is bytes and len(b)<=16*2**20 for p,b in metadata.items())and sum(map(len,metadata.values()))<=128*2**20,'bounded immutable metadata')
 checked={}
 def raw(ref):
  need(type(ref)is dict and set(ref)=={'path','sha256'},'closed source descriptor')
  p,h=ref['path'],ref['sha256'];b=metadata.get(p)
  need(type(b)is bytes and digest(b)==h,'exact source metadata '+str(p))
  need(p not in checked or checked[p]==h,'consistent source map');checked[p]=h;return b
 def doc(ref):return json.loads(raw(ref))
 documents={k:doc(FIXED[k])for k in ('adapter_root','adapter_peer','generation','capture_root','capture_peer')}
 adapter_root=documents['adapter_root'];adapter_peer=documents['adapter_peer'];capture_root=documents['capture_root'];capture_peer=documents['capture_peer'];generation=documents['generation']
 for role,root,peer,source,peer_ref in [('adapter',adapter_root,adapter_peer,FIXED['adapter'],FIXED['adapter_peer']),('capture',capture_root,capture_peer,capture_root['source'],FIXED['capture_peer'])]:
  need(root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and root['independent_source_review']==peer_ref,'explicit reviewed '+role+' source')
  need(root['checked_files'].get(source['path'])==source['sha256'],'root exact '+role+' source pin')
  need(peer['source_review_passed']is True and peer['blocking_findings']==[],'independent '+role+' source review')
  for record in(root,peer):need(all(record[k]is False for k in FALSE),'source review grants no operational authority')
 need(adapter_peer['checked_files'].get(FIXED['adapter']['path'])==FIXED['adapter']['sha256'],'peer exact adapter source')
 need(capture_root['checked_files']==capture_peer['proposed_runtime_checked_files']and len(capture_root['checked_files'])==10,'exact concrete10 source map')
 need(generation['schema']=='promotion_v13_root_capture_packet_source_generation_v1'and generation['issuer']=='root'and len(generation['outputs'])==6,'exact six source packet')
 need(all(generation[k]is False for k in ('operational_request_or_acceptance_issued','preparation_or_provider_or_runtime_main_called','runtime_admission',*FALSE)),'source-only generation')
 for p,h in capture_root['checked_files'].items():raw({'path':p,'sha256':h})
 for p,ref in generation['outputs'].items():
  need(p==ref['path']and capture_root['checked_files'].get(p)==ref['sha256'],'all six outputs in capture source review')
  need(len(raw({'path':p,'sha256':ref['sha256']}))==ref['bytes'],'exact generated source length')
 generation_parameters=doc({k:generation['parameters'][k]for k in ('path','sha256')})
 need(capture_root['separate_required_runtime_data_inputs']=={generation_parameters[k]['path']:generation_parameters[k]['sha256']for k in ('binding','selected_history')},'separate direct-input descriptors conserved')
 source=capture_root['source'];source_dir=str(Path(source['path']).parent)
 request_ref={'path':source_dir+'/root-request-template.json','sha256':capture_root['checked_files'][source_dir+'/root-request-template.json']}
 request=doc(request_ref)
 need(request['binding']==generation_parameters['binding'],'request binds actual selected binding')
 parameters={'schema':'promotion_v13_held_control_parameters_v1','role':'capture_issue','paths':{'root_launch':ROOT_LAUNCH},'descriptors':{'source':source,'root_source_review':FIXED['capture_root'],'root_request_template':request_ref,'command_template':capture_root['command_template']},**FALSE}
 adapter_raw=raw(FIXED['adapter']);namespace={'__name__':'_held_exact_capture_request_adapter','__file__':FIXED['adapter']['path']}
 exec(compile(adapter_raw,FIXED['adapter']['path'],'exec',dont_inherit=True,optimize=0),namespace)
 need(namespace['PROPOSAL']==FIXED['proposal']and namespace['COMMAND_BASELINES']['capture_issue']==FIXED['old_command'],'fixed adapter metadata roots')
 raw(FIXED['proposal']);raw(FIXED['old_command']);baseline=raw(FIXED['baseline'])
 candidate,conservation=namespace['build_control']('capture_issue',baseline,parameters,metadata)
 need(len(conservation['exact_literal_changes'])==6 and all(row['count']==1 for row in conservation['exact_literal_changes']),'exact six single literal retargets')
 need(conservation['unchanged_definitions']==['read','save']and conservation['all_other_module_AST_unchanged']is True and conservation['raw_resource_terminal_request_and_acceptance_predicates_unchanged']is True,'all nonliteral behavior conserved')
 # Parse only. This candidate contains top-level request issuance and must never
 # be imported/executed by source-generation or independent-review programs.
 ast.parse(candidate)
 return candidate,{'schema':'promotion_v13_concrete_capture_issuer_source_generation_v1','adapter':FIXED['adapter'],'adapter_root_source_review':FIXED['adapter_root'],'adapter_independent_source_review':FIXED['adapter_peer'],'capture_root_source_review':FIXED['capture_root'],'capture_packet_generation':FIXED['generation'],'parameters':parameters,'conservation':conservation,'candidate_sha256':digest(candidate),'candidate_bytes':len(candidate),'future_operational_source_path':ROOT_LAUNCH+'/issue-request.py','future_dispatch_requires_exact_root_source_review_sha256_argument':FIXED['capture_root']['sha256'],'checked_source_metadata':dict(sorted(checked.items())),'runtime_root_launch_directory_created_or_written':False,'candidate_imported_or_executed':False,'actual_request_issued':False,'actual_runtime_command_requested':False,'runtime_admission':False,**FALSE}
def main():
 need(bool(sys.flags.isolated and sys.dont_write_bytecode),'isolated bytecode-free source generation')
 metadata={}
 def read(ref):
  p=Path(ref['path']);need(p.is_relative_to(Path(C))and p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20,'bounded source metadata path')
  b=p.read_bytes();need(digest(b)==ref['sha256'],'exact fixed metadata hash');metadata[str(p)]=b;return b
 for ref in FIXED.values():read(ref)
 root=json.loads(metadata[FIXED['capture_root']['path']]);generation=json.loads(metadata[FIXED['generation']['path']])
 for p,h in root['checked_files'].items():read({'path':p,'sha256':h})
 read({k:generation['parameters'][k]for k in ('path','sha256')})
 candidate,report=derive(metadata)
 outputs={}
 for name,b in [('issue-request.held.py',candidate),('parameters.json',encode(report['parameters'])),('source-generation.json',encode(report))]:
  p=O/name
  with p.open('xb')as stream:stream.write(b)
  outputs[name]={'path':str(p),'sha256':digest(b),'bytes':len(b)}
 print(json.dumps({'outputs':outputs,'literal_changes':6,'metadata_files':len(report['checked_source_metadata']),'runtime_admission':False,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
