"""Independent concrete held capture issuer review. Never executes the issuer."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft'
A=D/'capture-issuer-generation-v1';O=Path(__file__).parent
checked={};checks=[]
def check(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def read(path,sha=None):
 p=Path(path);check('bounded source domain '+p.name,p.is_relative_to(C)and not p.is_symlink());raw=p.read_bytes();check('bounded source metadata '+p.name,len(raw)<=16*2**20)
 h=digest(raw);check('exact source pin '+p.name,sha is None or sha==h);check('source map consistency '+p.name,str(p)not in checked or checked[str(p)]==h);checked[str(p)]=h;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
generation=doc(A/'source-generation.json','f095d24cff247dca6ebdca9b6c2f95595d6acf7b36f793f008dbfeb423343441')
candidate=read(A/'issue-request.held.py','90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396')
parameters=doc(A/'parameters.json')
check('held parameter JSON equals generation',parameters==generation['parameters'])
check('20 exact source metadata leaves',len(generation['checked_source_metadata'])==20)
metadata={path:read(path,sha)for path,sha in generation['checked_source_metadata'].items()}
for key in ('actual_request_issued','actual_runtime_command_requested','runtime_root_launch_directory_created_or_written','candidate_imported_or_executed','runtime_admission','execution_authorization','proof_acceptance','full_port_complete'):check('source-only generation '+key,generation[key]is False)
check('candidate exact size',len(candidate)==generation['candidate_bytes']==3544)
check('candidate exact hash',digest(candidate)==generation['candidate_sha256'])
root_ref=generation['capture_root_source_review'];root=json.loads(metadata[root_ref['path']])
check('actual rootv9 SHA',root_ref['sha256']=='5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b')
check('root actual source clearance',root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and all(root[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
check('all10 actual source pins authenticated',len(root['checked_files'])==10 and all(digest(metadata[p])==h for p,h in root['checked_files'].items()))
adapter_ref=generation['adapter'];adapter=metadata[adapter_ref['path']]
check('exact selected adapter02',adapter_ref['sha256']=='ff6c53226d00b23c3c18f869cbead411806bdf81ba8b0980227d07e01b577f87')
ns={'__name__':'_independent_pure_issuer_adapter','__file__':adapter_ref['path']}
exec(compile(adapter,adapter_ref['path'],'exec',dont_inherit=True,optimize=0),ns)
baseline_ref=generation['conservation']['baseline'];baseline=metadata[baseline_ref['path']]
rederived,conservation=ns['build_control']('capture_issue',baseline,parameters,metadata)
check('independent exact pure adapter rederivation',rederived==candidate)
check('conservation equals retained report',conservation==generation['conservation'])
# An independent complete AST reconstruction uses only these six literal changes.
mapping={
 'persistent-string-promotion-boundary-preparation-source-v8':'persistent-string-promotion-boundary-preparation-source-v9',
 'persistent-string-promotion-boundary-preparation-root-launch-v9':'persistent-string-promotion-boundary-preparation-root-launch-v10',
 'persistent-string-promotion-boundary-preparation-root-source-review-v8.json':'persistent-string-promotion-boundary-preparation-root-source-review-v9.json',
 'persistent-string-promotion-boundary-preparation-root-disposition-v9.json':'persistent-string-promotion-boundary-preparation-root-disposition-v10.json',
 'persistent-string-promotion-boundary-preparation-v9':'persistent-string-promotion-boundary-preparation-v10',
 'persistent-string-promotion-boundary-bindings-v7':'persistent-string-promotion-boundary-bindings-v10'}
oldtree=ast.parse(baseline);newtree=ast.parse(candidate);counts={k:0 for k in mapping}
class Expected(ast.NodeTransformer):
 def visit_Constant(self,node):
  if type(node.value)is str and node.value in mapping:counts[node.value]+=1;node.value=mapping[node.value]
  return node
expected=Expected().visit(copy.deepcopy(oldtree))
check('exactly six single literal changes',counts=={k:1 for k in mapping})
check('entire remaining issuer AST identical',ast.dump(expected,include_attributes=False)==ast.dump(newtree,include_attributes=False))
olddefs={n.name:ast.get_source_segment(baseline.decode(),n)for n in oldtree.body if isinstance(n,ast.FunctionDef)}
newdefs={n.name:ast.get_source_segment(candidate.decode(),n)for n in newtree.body if isinstance(n,ast.FunctionDef)}
check('both original helpers byte-identical',olddefs==newdefs and set(olddefs)=={'read','save'})
text=candidate.decode()
for label,marker in {
 'runtime root review SHA remains explicit CLI argument':"p.add_argument('--root-source-review-sha256',required=True)",
 'unissued source-review SHA remains NULL':"template['runner_root_source_review']=={'path':str(review_path),'sha256':None}",
 'root review and no authority exact':"review['execution_authorization']is review['proof_acceptance']is review['full_port_complete']is False",
 'exact request and command template checked map':"review['checked_files'][command_ref['path']]==command_ref['sha256']",
 'unchanged resource floor':"min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30",
 'request issuance stays late':"template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();template['runner_root_source_review']['sha256']=a.root_source_review_sha256",
 'dispatch source/hash arguments unchanged':"argv[5]==template['source']['path'] and argv[6]==argv[7]==template['source']['sha256']",
 'dispatch last argument exact new request hash':"argv[-1]=request['sha256']",
 'exclusive writes and fsync':"with path.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())"
}.items():check(label,marker in text)
command_ref=parameters['descriptors']['command_template'];request_ref=parameters['descriptors']['root_request_template']
command=json.loads(metadata[command_ref['path']]);request=json.loads(metadata[request_ref['path']])
check('actual request exact10 unissued',len(request)==10 and request['issued_utc']is None and request['runner_root_source_review']=={'path':root_ref['path'],'sha256':None})
check('actual command exact9 unissued',len(command['argv'])==9 and command['argv'][-1]is None)
check('actual source/root/template join',request['source']==root['source']==parameters['descriptors']['source']and root['command_template']==command_ref and root['checked_files'][request_ref['path']]==request_ref['sha256'])
check('actual binding stays separate direct-read',request['binding']['sha256']=='7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'and root['separate_required_runtime_data_inputs'][request['binding']['path']]==request['binding']['sha256'])
# Review and call only the author's pure derive function; the generator main and
# operational held issuer are never executed/imported.
generator=read(A/'generate.py');gtree=ast.parse(generator)
check('generator main guard only operational entrypoint',isinstance(gtree.body[-1],ast.If)and ast.unparse(gtree.body[-1].test)=="__name__ == '__main__'")
g={'__name__':'_independent_issuer_generator_source_only','__file__':str(A/'generate.py')}
exec(compile(generator,str(A/'generate.py'),'exec',dont_inherit=True,optimize=0),g)
gen_candidate,gen_report=g['derive'](metadata)
check('generator derive exact bytes/report',gen_candidate==candidate and gen_report==generation)
def refuse(label,call):
 try:call()
 except(ValueError,KeyError,AssertionError,TypeError):checks.append(label);return
 raise AssertionError('unexpected acceptance '+label)
for key in ('capture_root','adapter','generation'):
 bad=dict(metadata);path=g['FIXED'][key]['path'];bad[path]+=b' '
 refuse('exact immutable dependency tamper '+key,lambda:g['derive'](bad))
bad=copy.deepcopy(parameters);bad['descriptors']['root_source_review']['sha256']='0'*64
refuse('wrong actual root descriptor refuses',lambda:ns['build_control']('capture_issue',baseline,bad,metadata))
bad=copy.deepcopy(parameters);bad['execution_authorization']=True
refuse('source metadata grants no invocation',lambda:ns['build_control']('capture_issue',baseline,bad,metadata))
# Finite directory-census contract is source-derived, not a current absence scan.
confirm_path=E/'persistent-string-promotion-boundary-preparation-source-v9/acceptance/confirm-preparation.candidate.py';confirm=metadata[str(confirm_path)].decode()
terminal=doc(E/'persistent-string-promotion-boundary-preparation-source-v9/terminal-collection-contract.json','6f943562db81e770b700b3d7fb78570cd3b24d294d0fea9d4a8ed24fe05053a5')
acceptance=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json','b811e0ca6ca182092d81272980556cac3d55af91af7149547f7adb726a5d5b46')
capsule_issuer=read(E/'persistent-string-promotion-final-boundary-review-root-launch-v8/issue-capsule.py','e283c49485e00c3a28e6361d5cbba2e63fb008e4d76d64cc784f4a165de732b1').decode()
check('two direct bounded capsule directory traversals', 'children=sorted(folder.iterdir());assert len(children)<=32'in capsule_issuer and 'for p in children:assert p.is_file()and not p.is_symlink();read(p)'in capsule_issuer)
check('full actual polls all retained by confirmer', "for index,poll in enumerate(collection['collections'],1):assert poll==obj(O/('poll-%03d.json'%index))"in confirm)
check('full11 collector required',len(terminal['collection_fields'])==11 and terminal['all_start_poll_terminal_returns_required']is True)
check('synchronous no-poll null session allowed','null for synchronous start/terminal with no polls'in acceptance['actual_tool_session'])
launch=parameters['paths']['root_launch']
check('all concrete future roots agree',terminal['collection_path']==acceptance['tool_terminal_collection_path']==launch+'/tool-terminal-collection.json')
fixed=['issue-request.py','confirm-preparation.py','resource-observation.json','command-request.json','start.json','tool-terminal-collection.json']
directory_contract={'schema':'promotion_v13_capture_root_launch_finite_directory_contract_v1','directory':launch,'direct_child_limit':32,'planned_fixed_direct_names':fixed,'planned_fixed_count':6,'actual_poll_name_pattern':'poll-%03d.json, one for each actual collection entry in order','poll_count':'q >= 0 from actual complete collection; no fabricated count','additional_actual_direct_children':'a >= 0; every real auxiliary file counted','necessary_count_equation':'6 + q + a <= 32; equivalently q + a <= 26','copied_confirmer_source':{'path':launch+'/confirm-preparation.py','sha256':'7bd9e63cbd564c6855c62ec3f1df3f1c8ad97ccac0643b6ec592ffa052b528c3'},'held_issuer_source':{'path':launch+'/issue-request.py','sha256':digest(candidate)},'issuer_generated_direct_children':['resource-observation.json','command-request.json'],'outside_directory_artifacts':['root request JSON under verification/cloud','capture payload outputs under boundary-preparation-v10','prepared history/result under boundary-bindings-v10','source-generation/review evidence under boundary-selection-v10-draft'],'all_actual_children_included_without_recursive_walk':True,'all_actual_children_regular_and_nonsymlink':True,'no_poll_or_evidence_pruning_to_fit_cap':True,'full_actual_terminal_collection_required':True,'current_directory_census_or_absence_observed':False,'root_launch_written_by_review':False,'future_census_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'directory-contract.json').open('x')as f:json.dump(directory_contract,f,sort_keys=True,indent=2);f.write('\n')
read(O/'directory-contract.json');read(Path(__file__))
review={'schema':'promotion_v13_concrete_capture_issuer_independent_source_review_v1','reviewer':'/root/control_adapters/request_controls_peer','source_author':'/root/control_adapters','source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'issue-request.held.py'),'sha256':digest(candidate)},'future_operational_source':{'path':launch+'/issue-request.py','sha256':digest(candidate)},'capture_root_source_review':root_ref,'source_generation':{'path':str(A/'source-generation.json'),'sha256':checked[str(A/'source-generation.json')]},'generator':{'path':str(A/'generate.py'),'sha256':checked[str(A/'generate.py')]},'exact_six_literal_retargeting':mapping,'all_other_issuer_AST_and_helper_bytes_unchanged':True,'actual_metadata_pure_rederivation_matches':True,'source_review_hash_remains_explicit_late_invocation_argument':'5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b','directory_contract':{'path':str(O/'directory-contract.json'),'sha256':checked[str(O/'directory-contract.json')]},'candidate_imported_or_executed':False,'root_launch_created_or_written':False,'actual_request_issued':False,'actual_runtime_command_requested':False,'actual_capture_performed':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'review.json').open('x')as f:json.dump(review,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'review_sha256':digest((O/'review.json').read_bytes()),'directory_contract_sha256':checked[str(O/'directory-contract.json')],'check_count':len(checks),'checked_files':len(checked),'source_review_passed':True,'candidate_imported_or_executed':False,'full_port_complete':False},sort_keys=True))
