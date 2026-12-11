"""Fictional metadata dictionaries only; no actual archives or backends."""
from pathlib import Path,PurePosixPath
import ast,copy,datetime,hashlib,json,math,re,shlex
H=Path(__file__).resolve().parent;C=H.parents[2];ROOT=C.parents[1]
def need(value,message):
    if not value:raise ValueError(message)
def same(a,b):
    if type(a)is not type(b):return False
    if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
    if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
    return a==b
def load(name,ns):
    tree=ast.parse((H/name).read_text());nodes=[n for n in tree.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<fictional source fixture>','exec'),ns);return ns
support={'datetime':datetime,'hashlib':hashlib,'json':json,'Path':PurePosixPath,'re':re,'ast':ast,'copy':copy,'math':math,'shlex':shlex}
m=load('source_migration_v11.draft.py',{**support,'ROOT':PurePosixPath(str(ROOT)),'CLOUD':PurePosixPath(str(C)),'require':need,'same_json':same})
h=load('recovery_operational_v11.draft.py',dict(support));checks=[]
def check(name,value):need(value,name);checks.append(name)
def rejects(name,call):
    try:call()
    except (ValueError,KeyError,TypeError,AssertionError):checks.append(name)
    else:raise AssertionError(name)
def ref(path,byte):return {'path':path,'sha256':byte*64}
parent=str(PurePosixPath(m['V11_POOL_MANIFEST']).parent)
manifest_ref=ref(m['V11_POOL_MANIFEST'],'1');archive_ref=ref(parent+'/whole-failed-generation.tar.gz','2')
before_ref=ref(parent+'/inventory-before.json','3');after_ref=ref(parent+'/inventory-after.json','4')
record_ref=ref('/fictional/root-disposition.json','5');review_ref=ref('/fictional/independent-review.json','6');collection_ref=ref('/fictional/failed-collection.json','7')
job={'session_id':73700,'role':'ordinary_proof_or_audit','exit_code':1,'actual_command_count':115,
 'receipt_refs':[ref('/fictional/receipt'+str(i)+'.json','8')for i in range(115)],
 'all_command_receipts_listed':True,'preservation':record_ref,'collection':collection_ref}
record={'schema':'persistent_string_promotion_later_failure_preservation_v7','issuer':'root','failed_session':73700,
 'failed_collection':collection_ref,'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,
 'proof_acceptance':False,'full_port_complete':False,'whole_generation_manifest':manifest_ref,'independent_review':review_ref}
before={name:{'path':path,'kind':'file','sha256':m['V11_POOL_OLD']}for name,path in
 [('generation/AguaLArenaPoolCopy0.v',m['V11_POOL_FAILED_SOURCE']),('controls/'+m['V11_POOL_SOURCE'].lstrip('/'),m['V11_POOL_SOURCE'])]}
manifest={'schema':'persistent_string_promotion_failed_generation_preservation_v5','outer_session':73700,'outer_exit_code':1,
 'source_before_sha256':m['V11_POOL_OLD'],'whole_generation_preserved':True,'originals_unchanged':True,
 'single_gzip_envelope_crc_size_eof_checked':True,'usable_as_origin':False,'kernel_executed':False,'proof_acceptance':False,
 'full_port_complete':False,'fresh_absence_claimed_by_worker':False,'archive':{**archive_ref,'bytes':1},
 'inventory_before_sha256':before_ref['sha256'],'inventory_after_sha256':after_ref['sha256'],
 'pins':{m['V11_POOL_SOURCE']:m['V11_POOL_OLD'],m['V11_POOL_FAILED_SOURCE']:m['V11_POOL_OLD']}}
review={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','reviewer':'fictional-independent-reviewer',
 'whole_generation_manifest':manifest_ref,'failed_collection':collection_ref,'blocking_findings':[],
 'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False,
 'checked_files':{v['path']:v['sha256']for v in (manifest_ref,archive_ref,before_ref,after_ref)}}
incident={'schema':'generation4_independent_fixture_scope_incident_root_disposition_v1','issuer':'root','actual_tool_session':17581,
 'actual_terminal_chunk':'df5bad','actual_terminal_exit_code':1,'actual_tool_return_collected':True,
 'checked_source_and_failure_records':[ref('/fictional/incident-control'+str(i),'9')for i in range(4)]}
for key in ('authorized_source_only_scope_respected','subprocess_fork_or_thread_created_by_fixture','production_worker_main_invoked',
 'ordinary_linux_job_receipt_available','pid_or_group_identity_available','fabricated_process_identity',
 'original_source_or_build_mutated_by_reviewed_fixture','temporary_archive_retained','actual_preservation_accepted','proof_acceptance','full_port_complete'):incident[key]=False
class Memory:
    def __init__(self):
        self.docs={record_ref['path']:copy.deepcopy(record),review_ref['path']:copy.deepcopy(review),manifest_ref['path']:copy.deepcopy(manifest),
         before_ref['path']:copy.deepcopy(before),after_ref['path']:copy.deepcopy(before),m['V10_INCIDENT']['path']:copy.deepcopy(incident)}
        self.pins={v['path']:v['sha256']for v in (record_ref,review_ref,manifest_ref,before_ref,after_ref,m['V10_INCIDENT'])}
        self.files={v['path']:v['sha256']for v in (*incident['checked_source_and_failure_records'],archive_ref)}
        self.files.update({m['V11_POOL_BEFORE']:m['V11_POOL_OLD'],m['V10_BEFORE_SOURCE']:m['V10_OLD_SHA'],
          m['V11_POOL_SOURCE']:m['V11_POOL_NEW'],m['V10_OLD_SOURCE']:m['V10_NEW_SHA'],'/fictional/ordinary':'a'*64})
        self.observed=[]
    def json(self,path,sha):assert self.pins[path]==sha;self.observed.append(('doc',path));return copy.deepcopy(self.docs[path])
    def file(self,path,sha):assert self.files[path]==sha;self.observed.append(('file',path,sha));return sha
    def raw(self,value):return self.file(value['path'],value['sha256'])
    def doc(self,value):return self.json(value['path'],value['sha256'])
    def bind(self,path,sha,retain=True,gate=False):assert gate is False;return self.file(path,sha)
def prov(memory=None,history=None):return m['_v11_pool_provenance'](memory or Memory(),history or {'jobs':[copy.deepcopy(job)]})
proof=prov();check('exact fictional Pool provenance accepted',proof['before_source']=={'path':m['V11_POOL_BEFORE'],'sha256':m['V11_POOL_OLD']})
for label,mutate in [('wrong failed session',lambda j:j.update(session_id=35992)),('bool session',lambda j:j.update(session_id=True)),
 ('wrong count',lambda j:j.update(actual_command_count=114)),('incomplete receipt vector',lambda j:j['receipt_refs'].pop()),
 ('incomplete assertion',lambda j:j.update(all_command_receipts_listed=False)),('successful failed job',lambda j:j.update(exit_code=0))]:
    j=copy.deepcopy(job);mutate(j);rejects(label,lambda j=j:prov(history={'jobs':[j]}))
rejects('duplicate failed job',lambda:prov(history={'jobs':[job,job]}))
rejects('fixture incident cannot become a job',lambda:prov(history={'jobs':[job,{'session_id':17581}]}))
mutations=[
 ('wrong manifest generation',manifest_ref,lambda d:d.update(schema='persistent_string_promotion_failed_generation_preservation_v4')),
 ('wrong manifest session',manifest_ref,lambda d:d.update(outer_session=35992)),
 ('wrong old source hash',manifest_ref,lambda d:d.update(source_before_sha256='0'*64)),
 ('unpreserved generation',manifest_ref,lambda d:d.update(whole_generation_preserved=False)),
 ('origin acceptance',record_ref,lambda d:d.update(usable_as_origin=True)),
 ('archive path substitution',manifest_ref,lambda d:d['archive'].update(path='/fictional/archive.gz')),
 ('missing old staged member',before_ref,lambda d:d.pop('generation/AguaLArenaPoolCopy0.v')),
 ('changed canonical member',before_ref,lambda d:d['controls/'+m['V11_POOL_SOURCE'].lstrip('/')].update(sha256='0'*64)),
 ('inventories differ',after_ref,lambda d:d.update(extra={})),
 ('manifest missing canonical pin',manifest_ref,lambda d:d['pins'].pop(m['V11_POOL_SOURCE'])),
 ('self review',review_ref,lambda d:d.update(reviewer='root')),
 ('review omits archive',review_ref,lambda d:d['checked_files'].pop(archive_ref['path'])),
 ('review accepts origin',review_ref,lambda d:d.update(usable_as_origin=True)),
]
for label,value,mutate in mutations:
    memory=Memory();mutate(memory.docs[value['path']]);rejects(label,lambda memory=memory:prov(memory))
memory=Memory();saved=copy.deepcopy(memory.files)
legacy={'v10_provenance':lambda i,h:{'before_source':{'path':m['V10_BEFORE_SOURCE'],'sha256':m['V10_OLD_SHA']}},
 'v11_pool_provenance':lambda i,h:prov(i,h)}
pins={m['V10_OLD_SOURCE']:m['V10_OLD_SHA'],m['V11_POOL_SOURCE']:m['V11_POOL_OLD'],'/fictional/ordinary':'a'*64}
h['v10_historical_checked_map'](memory,pins,legacy,{'jobs':[job]})
check('both historical checked-map pairs use retained physical paths',
 ('file',m['V10_BEFORE_SOURCE'],m['V10_OLD_SHA'])in memory.observed and('file',m['V11_POOL_BEFORE'],m['V11_POOL_OLD'])in memory.observed)
check('ordinary checked-map pin remains mandatory',('file','/fictional/ordinary','a'*64)in memory.observed)
check('historical checked-map does not rewrite physical map',memory.files==saved)
bad=dict(pins);bad[m['V11_POOL_SOURCE']]='0'*64;rejects('unexpected Pool digest is not remapped',lambda:h['v10_historical_checked_map'](Memory(),bad,legacy,{'jobs':[job]}))
bad=dict(pins);bad['/fictional/third-mapping']='b'*64;rejects('third mapping receives no authority',lambda:h['v10_historical_checked_map'](Memory(),bad,legacy,{'jobs':[job]}))
record={'schema':'promotion_v11_draft02_provenance_core_fixtures_v1','check_count':len(checks),'checks':checks,'status':'SOURCE_CANDIDATE',
 'scope':'Owned in-memory fictional provenance and checked-map routing; fake readers are not cryptographic or physical authentication.',
 'actual_preservation_verified':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'provenance-core-fixture-results.json').open('x')as out:json.dump(record,out,sort_keys=True,indent=2);out.write('\n')
print(json.dumps({'checks':len(checks),'status':'SOURCE_CANDIDATE','actual_preservation_verified':False},sort_keys=True))
