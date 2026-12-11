"""Independent author fixtures for exact additive source rules; no build/census."""
import ast,copy,hashlib,json
from pathlib import Path
D=Path(__file__).parent
raw=(D/'assemble.final.py').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='1ef8cd6b9fa0252e16a1cebe2dcbe1076fbe7efa98cb710eb757b0178573de92'
scope={'__name__':'selection_v8_fixture_definitions','__file__':str(D/'assemble.final.py')}
exec(compile(raw,str(D/'assemble.final.py'),'exec'),scope)
cases=[]
def check(name,value):
 assert value,name;cases.append({'name':name,'passed':True})
def rejects(name,call):
 try:call()
 except (ValueError,AssertionError,TypeError,KeyError):check(name,True)
 else:raise AssertionError(name+' accepted')
orig=str(scope['RESTORED']);held=str(scope['HELD']);old=scope['RESTORED_SHA'];new=scope['HELD_SHA']
base={orig:old,'/workspace/fictional/source.py':'a'*64}
result,redirects=scope['merge'](base,[('superseded review',{orig:new})])
check('base two pins retained and exact held source appended',result=={**base,held:new})
check('one exact historical declaration projection',redirects==[{'from':orig,'to':held,'sha256':new,'declared_by':'superseded review'}])
check('base map not mutated',base=={orig:old,'/workspace/fictional/source.py':'a'*64})
check('physical original f339 is not redirected',scope['project'](orig,old)==orig)
check('other path with held hash is not redirected',scope['project']('/workspace/fictional/other.py',new)=='/workspace/fictional/other.py')
check('other hash at original path is not redirected',scope['project'](orig,'e'*64)==orig)
rejects('wrong hash at original conflicts',lambda:scope['merge'](base,[('bad',{orig:'e'*64})]))
rejects('held target conflict rejected',lambda:scope['merge']({**base,held:'f'*64},[('bad',{orig:new})]))
rejects('unrelated base pin conflict rejected',lambda:scope['merge'](base,[('bad',{'/workspace/fictional/source.py':'b'*64})]))
result,redirects=scope['merge'](base,[('direct held',{held:new}),('historical held',{orig:new}),('current original',{orig:old})])
check('duplicate consistent declarations converge without base mutation',result=={**base,held:new}and len(redirects)==1)
for name,path,h in [('relative path','relative.py','a'*64),('parent traversal','/workspace/../outside.py','a'*64),('double slash','/workspace//source.py','a'*64),('dotenv','/workspace/.env','a'*64),('short hash','/workspace/x.py','a'),('uppercase hash','/workspace/x.py','A'*64),('null hash','/workspace/x.py',None)]:
 rejects(name,lambda path=path,h=h:scope['project'](path,h))
large={'/workspace/fictional/%05d.py'%i:'a'*64 for i in range(8192)}
rejects('literal 8192 cap unchanged',lambda:scope['merge'](large,[('one extra',{'/workspace/fictional/extra.py':'b'*64})]))
check('literal resource limits preserved',(scope['MAX_FILES'],scope['MAX_LEAF'],scope['MAX_TOTAL'],scope['MAX_METADATA'])==(8192,256*2**20,2*2**30,16*2**20))
check('strict recursive comparison distinguishes bool and int',not scope['same']({'flag':False},{'flag':0}))
root_path,root_sha=scope['ROOTS']['failure']
root_raw=root_path.read_bytes();assert hashlib.sha256(root_raw).hexdigest()==root_sha
failure=json.loads(root_raw)
scope['validate_failure'](failure);check('exact root failed capture accepted as failure evidence',True)
mutations=[('wrong session',lambda d:d.__setitem__('tool_session',39653)),('boolean exit',lambda d:d.__setitem__('tool_terminal_exit_code',True)),('wrong exit',lambda d:d.__setitem__('tool_terminal_exit_code',0)),('positive payload reads',lambda d:d.__setitem__('payload_read_count',1)),('boolean payload zero',lambda d:d.__setitem__('payload_read_count',False)),('missing explicit supersession',lambda d:d.__setitem__('superseded_review_not_authority_for_new_admission',False)),('wrong held record',lambda d:d['superseded_selection_root_review'].__setitem__('sha256','e'*64)),('wrong restored source',lambda d:d['canonical_historical_helper_restored'].__setitem__('sha256',new)),('wrong retained source',lambda d:d['collision_source'].__setitem__('sha256',old))]
for key in ('actual_full_preparation_accepted','actual_prepare_called','ordinary_proof_or_audit_job_created','proof_sources_modified','selected_payload_hashes_reverified','current_process_absence_observed','proof_acceptance','full_port_complete','gate_issued','compiler_launch_authorized'):
 mutations.append(('authority flag '+key,lambda d,key=key:d.__setitem__(key,True)))
for name,mutate in mutations:
 candidate=copy.deepcopy(failure);mutate(candidate);rejects(name,lambda candidate=candidate:scope['validate_failure'](candidate))
tree=ast.parse(raw)
opens=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='open']
check('every file publication uses exclusive xb',len(opens)==1 and ast.literal_eval(opens[0].args[0])=='xb')
check('no process scanner subprocess or production prepare reference',not any(isinstance(n,ast.Name)and n.id in ('subprocess','scan_groups','full_prepare','prepare','Popen')for n in ast.walk(tree)))
report={'schema':'persistent_string_promotion_selection_v8_source_fixture_checks_v1','source':{'path':str(D/'assemble.final.py'),'sha256':hashlib.sha256(raw).hexdigest()},'fixture_source':{'path':str(Path(__file__)),'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},'root_failure':{'path':str(root_path),'sha256':root_sha},'checks':cases,'check_count':len(cases),'selection_build_or_census_called':False,'actual_prepare_executed':False,'selected_payload_contents_read':False,'current_process_absence_observed':False,'proof_acceptance':False,'full_port_complete':False}
encoded=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with(D/'source-checks.json').open('xb')as out:out.write(encoded)
print(json.dumps({'check_count':len(cases),'report_sha256':hashlib.sha256(encoded).hexdigest(),'selection_build_or_census_called':False,'full_port_complete':False},sort_keys=True))
