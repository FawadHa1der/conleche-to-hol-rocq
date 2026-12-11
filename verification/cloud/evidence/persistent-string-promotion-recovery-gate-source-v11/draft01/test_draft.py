"""Bounded in-memory fixtures and AST checks; no production reader or job runs."""
from pathlib import Path, PurePosixPath
import ast, copy, datetime, hashlib, json, math, re, shlex
H=Path(__file__).resolve().parent;C=H.parents[2];ROOT=C.parents[1]
checks=[]
def check(name,value):
    if not value:raise AssertionError(name)
    checks.append(name)
def rejects(name,call):
    try:call()
    except (ValueError,KeyError,TypeError,AssertionError):checks.append(name)
    else:raise AssertionError(name+' was accepted')
def selected(path,ns):
    tree=ast.parse(path.read_text())
    nodes=[n for n in tree.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<in-memory source fixture definitions>','exec'),ns)
    return ns
support={'datetime':datetime,'hashlib':hashlib,'json':json,'Path':PurePosixPath,'re':re,'ast':ast,'copy':copy,'math':math,'shlex':shlex}
hist=selected(H/'recovery_operational_v11.draft.py',dict(support))
mig=selected(H/'source_migration_v11.draft.py',{**support,'ROOT':PurePosixPath(str(ROOT)),
 'CLOUD':PurePosixPath(str(C)),'require':hist['need'],'same_json':hist['same']})
class Bomb:
    def __getattr__(self,name):raise AssertionError('backend access while HELD: '+name)
rejects('migration public entry held before reader access',lambda:mig['v11_verify_current_recipe'](Bomb(),None,None,None,None))
rejects('pool provenance public entry held before reader access',lambda:mig['v11_pool_provenance'](Bomb(),None))
rejects('helper validate held before reader access',lambda:hist['validate'](Bomb(),None,None,None,None,None,None,None,None))
rejects('helper later_history held before reader access',lambda:hist['later_history'](Bomb(),None,None,None,None))
rejects('generation5 route is closed before reader access',lambda:hist['v11_generation5_collected_pair'](Bomb(),None,None,None))
check('all11 migration anchors null',len(mig['V11_ACTUAL_ANCHORS'])==11 and all(v is None for v in mig['V11_ACTUAL_ANCHORS'].values()))
check('all generation5 source route descriptors null',all(v is None for v in mig['V11_GENERATION5_ROUTE'].values()))

# Only finite source metadata under this repository is read. Artifact paths in
# those documents are logical fixture labels: they are never opened.
docs={};hashes={}
def source_doc(ref):
    path=Path(ref['path']);assert path.is_relative_to(C),str(path)
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==ref['sha256']
    docs[str(path)]=json.loads(raw);hashes[str(path)]=ref['sha256'];return docs[str(path)]
old_recovery=source_doc(mig['V11_FROZEN_V10'])
r5=source_doc(old_recovery['current_recipe']);r6=source_doc(mig['V11_V6_RECIPE'])
for recipe in (r5,r6):
    for key in ('concrete_recipe','expected_request','source_delta','plan','pins','reuse_derivation'):source_doc(recipe[key])
d5=docs[r5['source_delta']['path']]
for key in ('old_plan','old_pins'):source_doc(d5[key])
source_doc(r6['pending_source_substitution'])
frozen_docs=copy.deepcopy(docs)
pool_prov={'schema':'persistent_string_promotion_v11_pool_historical_source_provenance_v1',
 'manifest':{'path':mig['V11_POOL_MANIFEST'],'sha256':'a'*64},
 'archive':{'path':str(PurePosixPath(mig['V11_POOL_MANIFEST']).parent/'whole-failed-generation.tar.gz'),'sha256':'b'*64},
 'before_source':{'path':mig['V11_POOL_BEFORE'],'sha256':mig['V11_POOL_OLD']}}
loop_prov={'schema':'persistent_string_promotion_v10_historical_source_provenance_v1',
 'manifest':{'path':mig['V10_MANIFEST'],'sha256':'c'*64},
 'archive':{'path':str(PurePosixPath(mig['V10_MANIFEST']).parent/'whole-failed-generation.tar.gz'),'sha256':'d'*64},
 'before_source':{'path':mig['V10_BEFORE_SOURCE'],'sha256':mig['V10_OLD_SHA']}}
file_pins={str(ROOT/row['path']):row['sha256']for row in docs[r6['plan']['path']]['modules'].values()}
for value in (pool_prov['archive'],loop_prov['archive'],pool_prov['before_source'],loop_prov['before_source'],
              r6['producer'],r6['baseline_partial_result']):file_pins[value['path']]=value['sha256']
pending=docs[r6['pending_source_substitution']['path']]
for key in ('candidate_source','repair_freeze','retained_before_source'):
    value=pending[key];file_pins[value['path']]=value['sha256']
class Memory:
    def __init__(self):self.docs=copy.deepcopy(frozen_docs);self.files=dict(file_pins);self.observed=[]
    def json(self,path,sha):
        path=str(path);assert hashes[path]==sha;self.observed.append(('json',path,sha));return copy.deepcopy(self.docs[path])
    def file(self,path,sha=None):
        path=str(path);assert self.files[path]==sha,(path,sha);self.observed.append(('file',path,sha));return sha
    def bind(self,path,sha,retain=True,gate=False):return self.file(path,sha)
    def raw(self,ref):return self.file(ref['path'],ref['sha256'])
    def doc(self,ref):return self.json(ref['path'],ref['sha256'])
base={'resource_contract':copy.deepcopy(r5['resource_contract']),'driver_sha256':r5['producer']['sha256'],
 'partial_certificate_sha256':r5['baseline_partial_result']['sha256'],'expected_reuse':577,'expected_fresh':117,
 'predecessor':{'fictional_sentinel':'must remain unchanged'}}
old_request=copy.deepcopy(docs[r5['expected_request']['path']]);old_request.update(
 build='/workspace/.proof-native/linux-persistent-string-promotion-v4',plan=d5['old_plan']['path'],source_pins=d5['old_pins']['path'])
old_argv=list(r5['command_argv'])
for flag,key in (('--build','build'),('--plan','plan'),('--source-pins','source_pins')):old_argv[old_argv.index(flag)+1]=old_request[key]
def fictional_original_recipe(reader,historical):
    # Explicitly mocked authority: exercise both original old source requests.
    # This is not an execution or a reproduction of the original full predicate.
    reader.file(mig['V10_OLD_SOURCE'],mig['V10_OLD_SHA'])
    reader.file(mig['V11_POOL_SOURCE'],mig['V11_POOL_OLD'])
    return {'outer_request_expected':copy.deepcopy(old_request),'command_argv':list(old_argv),
      'python':docs[r5['concrete_recipe']['path']]['python_historical_identity'],
      'plan_sha256':d5['old_plan']['sha256'],'source_pins_sha256':d5['old_pins']['sha256']}
mig['verify_recipe']=fictional_original_recipe
recovery={'schema':'persistent_string_promotion_recovery_source_plan_v11','current_recipe':mig['V11_V6_RECIPE'],
 'recipe':mig['V11_V6_RECIPE'],'command_argv':r6['command_argv'],'resource_contract':r6['resource_contract']}
def core(memory=None,record=None):
    return mig['_v11_verify_current_recipe'](memory or Memory(),record or recovery,copy.deepcopy(base),loop_prov,pool_prov)
memory=Memory();current,recipe=core(memory)
check('frozen V10 through Pool-only outer reader reaches V6 core',recipe['plan']==r6['plan'])
check('historical predecessor unchanged',current['predecessor']==base['predecessor'])
check('old Loop observed only at retained physical path',('file',mig['V10_BEFORE_SOURCE'],mig['V10_OLD_SHA'])in memory.observed and ('file',mig['V10_OLD_SOURCE'],mig['V10_OLD_SHA'])not in memory.observed)
check('old Pool observed only at retained physical path',('file',mig['V11_POOL_BEFORE'],mig['V11_POOL_OLD'])in memory.observed and ('file',mig['V11_POOL_SOURCE'],mig['V11_POOL_OLD'])not in memory.observed)
check('current Loop9b remains canonical',('file',mig['V10_OLD_SOURCE'],mig['V10_NEW_SHA'])in memory.observed)
check('current Pool5167 remains canonical',('file',mig['V11_POOL_SOURCE'],mig['V11_POOL_NEW'])in memory.observed)
check('reader metadata not rewritten',memory.docs==frozen_docs)
view=mig['V11PoolHistoricalSourceView'](Memory(),'snapshot',pool_prov)
for sha in (None,'0'*64,mig['V11_POOL_NEW']):
    rejects('historical Pool rejects non-old digest '+str(sha),lambda sha=sha:view.file(mig['V11_POOL_SOURCE'],sha))
rejects('historical Pool rejects wrong retained digest',lambda:view.file(mig['V11_POOL_BEFORE'],'0'*64))
view.file(mig['V10_OLD_SOURCE'],mig['V10_NEW_SHA']);checks.append('Pool wrapper leaves current Loop request unchanged')
bad=copy.deepcopy(pool_prov);bad['before_source']['path']=bad['before_source']['path'].replace('/before/','/after/')
rejects('Pool view rejects substituted retained path',lambda:mig['V11PoolHistoricalSourceView'](Memory(),'snapshot',bad))
badmem=Memory();badmem.files[mig['V11_POOL_SOURCE']]=mig['V11_POOL_OLD']
rejects('unpromoted current canonical Pool fails',lambda:core(badmem))
mutations=[
 ('resource policy',r6['plan']['path'],lambda d:d['modules']['AguaLArenaPoolCopy0Loop'].update(sha256='0'*64)),
 ('extra actual anchor',mig['V11_V6_RECIPE']['path'],lambda d:d['actual_anchors'].update(extra=None)),
 ('non-null actual anchor',mig['V11_V6_RECIPE']['path'],lambda d:d['actual_anchors'].update(canonical_promotion={})),
 ('failed V4 accepted',mig['V11_V6_RECIPE']['path'],lambda d:d.update(failed_v4_generation_reusable_or_accepted=True)),
 ('failed V5 accepted',mig['V11_V6_RECIPE']['path'],lambda d:d.update(failed_v5_generation_reusable_or_accepted=True)),
 ('resource changed',mig['V11_V6_RECIPE']['path'],lambda d:d['resource_contract']['fixed_arguments'].update(compile_seconds=301)),
 ('producer changed',mig['V11_V6_RECIPE']['path'],lambda d:d['producer'].update(sha256='0'*64)),
 ('partition order changed',r6['reuse_derivation']['path'],lambda d:d['reuse_in_new_topological_order'].reverse()),
 ('failed reuse allowed',r6['reuse_derivation']['path'],lambda d:d.update(failed_v5_artifacts_reusable=True)),
 ('pending marked promoted',r6['pending_source_substitution']['path'],lambda d:d.update(canonical_promoted=True)),
 ('delta predecessor changed',r6['source_delta']['path'],lambda d:d['old_pins'].update(sha256='0'*64)),
 ('second module changed',r6['plan']['path'],lambda d:d['modules']['AguaLArenaPoolCopy0Memory'].update(sha256='0'*64)),
]
for name,path,mutate in mutations:
    m=Memory();mutate(m.docs[path]);rejects(name,lambda m=m:core(m))

# Source-bound signed-exit unit fixtures. Reading these two retained finite JSON
# records does not execute or accept their historical job or current artifacts.
metadata=source_doc(hist['V11_FAILURE_METADATA'])
retained=C/'evidence/persistent-string-promotion-v5-failure-root-metadata-v1/retained/failed-attempt/receipt.json'
raw=retained.read_bytes();assert hashlib.sha256(raw).hexdigest()==hist['V11_FAILED_RECEIPT']['sha256'];failed_receipt=json.loads(raw)
class FailureMemory:
    def __init__(self):self.metadata=copy.deepcopy(metadata);self.reads=[]
    def doc(self,ref):assert ref==hist['V11_FAILURE_METADATA'];self.reads.append(ref);return self.metadata
prefix='/workspace/.proof-native/linux-persistent-string-promotion-v5/evidence/'
job={'session_id':73700,'role':'ordinary_proof_or_audit','exit_code':1,'actual_command_count':115,'all_command_receipts_listed':True,
 'receipt_refs':[{'path':p,'sha256':h}for p,h in metadata['checked_files'].items()if p.startswith(prefix)and p.endswith('/receipt.json')],
 **copy.deepcopy(hist['V11_FAILED_JOB_ANCHORS'])}
def stopped(j=None,r=None,ref=None,m=None):return hist['v11_receipt_exit'](m or FailureMemory(),j or job,ref or hist['V11_FAILED_RECEIPT'],r or failed_receipt)
check('exact stopped receipt preserves primitive -15',stopped()==-15)
for code in (0,1,17):check('unchanged nonnegative branch '+str(code),hist['v11_receipt_exit'](Bomb(),None,None,{'exit_code':code})==code)
for code in (True,False,-1,-9,-16,'-15',-15.0):
    value=copy.deepcopy(failed_receipt);value['exit_code']=code;rejects('unsupported exit '+repr(code),lambda value=value:stopped(r=value))
for name,field,value in [('wrong session','session_id',73701),('bool session','session_id',True),('wrong role','role','whole_failed_generation_preservation'),('successful outer','exit_code',0),('incomplete count','actual_command_count',114),('incomplete assertion','all_command_receipts_listed',False)]:
    j=copy.deepcopy(job);j[field]=value;rejects(name,lambda j=j:stopped(j=j))
for key in ('collection','outcome','launch_start'):
    j=copy.deepcopy(job);j[key]['sha256']='0'*64;rejects('changed job '+key,lambda j=j:stopped(j=j))
for name,mutate in [('negative success',lambda r:r.update(status='command_passed_not_proof_accepted')),
 ('missing stop',lambda r:r.update(stop_action=[])),('different signal',lambda r:r['stop_action'][0].update(signal=9)),
 ('different leader',lambda r:r['leader'].update(start_ticks=1)),('different command',lambda r:r['command'].__setitem__(-1,'Other.v')),
 ('different policy',lambda r:r['policy'].update(timeout_seconds=301)),('proof accepted',lambda r:r.update(proof_acceptance=True))]:
    r=copy.deepcopy(failed_receipt);mutate(r);rejects(name,lambda r=r:stopped(r=r))
j=copy.deepcopy(job);j['receipt_refs'][-1]=j['receipt_refs'][0];rejects('duplicate receipt in115 vector',lambda:stopped(j=j))
m=FailureMemory();m.metadata['whole_failed_generation_archived']=True;rejects('immutable disposition cannot be upgraded',lambda:stopped(m=m))

record={'schema':'promotion_v11_held_source_fixtures_v1','checks':checks,'check_count':len(checks),
 'scope':'In-memory fictional routing/metadata mutations, explicit mock of original V4 recipe predicate, and finite source/retained-receipt inspection. No original authority replay, physical proof capture, archive read or actual admission.',
 'original_v4_predicate_reproduced':False,'actual_generation5_route_implemented':False,'status':'HELD',
 'runtime_prepare_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'fixture-results-attempt01.json').open('x')as out:json.dump(record,out,sort_keys=True,indent=2);out.write('\n')
print(json.dumps({'check_count':len(checks),'status':'HELD','proof_acceptance':False,'full_port_complete':False},sort_keys=True))
