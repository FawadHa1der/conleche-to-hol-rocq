"""Pure source conservation using authenticated retained failure metadata only."""
import ast,copy,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=Path(__file__).parent;OLD=E/'persistent-string-promotion-generation6-preservation-source-v1';P=E/'persistent-string-promotion-generation7-failure-independent-v1'
checked={};checks=[]
def read(p,h):
 a=p.lstat();assert p.resolve()==p and stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=16*2**20;b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h;checked[str(p)]=h;return b
def doc(r):return json.loads(read(Path(r['path']),r['sha256']))
def check(name,fn,accept=True):
 try:fn()
 except(ValueError,AssertionError,KeyError,TypeError):assert not accept,name
 else:assert accept,name
 checks.append({'name':name,'accepted':accept})
results=doc({'path':str(P/'results.json'),'sha256':'2f7634278e57a6fe14ba97cd7bd184f6cb697cf064593db9389f8afa48d05603'})
meta=doc(results['history_control_metadata']);c=doc(results['generation_stat_census']);markers=doc(results['marker_copy_metadata']);failed=doc(results['retained_copies'][results['failed_receipt']['path']])
history={'prior_leaders':meta['prior_leaders'],'new_leaders':meta['new_leaders'],'leaders':meta['all_recorded_leaders'],'required_absent_pids':meta['all_control_pids'],'new_controls':meta['new_control_pids'],'actual_tool_chunks':['9c7cf9','945b4f','9a35e0','e98a5f','d92acb']}
census={'file_count':c['file_count'],'directory_count_including_root':c['directory_count_including_root'],'regular_file_bytes':c['total_file_bytes']}
derive=read(H/'derive-source-v2.py','cd6d7e2f8f289dcf6305d61d194d9297fb44ab9083227ac64df0a97642873904');ns={'__name__':'source_derivation_only'};exec(compile(derive,str(H/'derive-source-v2.py'),'exec',dont_inherit=True,optimize=0),ns)
worker=read(OLD/'worker.py','c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28').decode();launcher=read(E/'persistent-string-promotion-generation6-preservation-root-source-v1/launch.py','9c7dc30503b2294c900311c09adae3b6e265e5482366f98ef24536bdea11849d').decode()
# Minimal declarations exercise only this pure renderer. They are not an emitted
# preservation pin map or a claim that the archive's full closure is assembled.
pins={ns['SOURCE']:ns['SOURCE_SHA'],ns['BUILD']+'/AguaLArenaNameStringPromotionPreparation.v':ns['SOURCE_SHA']}
args=[worker,pins,str(E/'persistent-string-promotion-generation7-preservation-metadata-v1/history.json'),history,census,failed,results['failed_receipt']['path'],118,markers['kind_counts'],'compile693 AguaLArenaNameStringPromotionPreparation.v: retained compiler syntax error; command exit1']
new,report,delta=ns['derive_worker'](*args);newlaunch,lreport=ns['derive_root_launcher'](launcher,history)
check('actual retained failure renders source in memory only',lambda:ast.parse(new))
check('root launcher renders in memory only',lambda:ast.parse(newlaunch))
check('all15 worker helpers conserved',lambda:(_ for _ in()).throw(AssertionError())if len(report['unchanged_non_main_functions'])!=15 else None)
check('all7 launcher helpers conserved',lambda:(_ for _ in()).throw(AssertionError())if len(lreport['unchanged_non_main_functions'])!=7 else None)
check('full archive/readback/padding block unchanged',lambda:(_ for _ in()).throw(AssertionError())if not report['archive_readback_padding_and_reinventory_bytes_identical']else None)
for label,index,key,value in [('wrong canonical source',1,ns['SOURCE'],'0'*64),('missing staged source',1,ns['BUILD']+'/AguaLArenaNameStringPromotionPreparation.v',None),('wrong receipt status',5,'status','resource_stopped'),('boolean compiler exit',5,'exit_code',True),('wrong compile timeout',5,'policy',dict(failed['policy'],timeout_seconds=301)),('wrong actual return vector',3,'actual_tool_chunks',history['actual_tool_chunks'][:-1]),('wrong marker boundary',8,'compiled',114),('invalid census',4,'file_count',0)]:
 values=copy.deepcopy(args)
 if value is None:del values[index][key]
 else:values[index][key]=value
 check(label+' rejected',lambda values=values:ns['derive_worker'](*values),False)
changed=worker.replace("'final preservation anchors changed'","'weakened final preservation anchors'")
check('removed final archive recheck marker rejected',lambda:ns['derive_worker'](changed,*args[1:]),False)
reportout={'schema':'generation7_preservation_pure_derivation_checks_v1','checks_passed':len(checks),'checks':checks,'checked_source_and_retained_metadata':checked,'worker_conservation':report,'root_conservation':lreport,'rendered_worker_in_memory_sha256':hashlib.sha256(new.encode()).hexdigest(),'rendered_launcher_in_memory_sha256':hashlib.sha256(newlaunch.encode()).hexdigest(),'minimal_pin_map_test_only_not_runtime_candidate':True,'full_worker_or_launcher_source_emitted':False,'native_payload_bytes_opened_or_hashed':False,'actual_worker_or_archive_executed':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'derivation-test-results.json').open('xb')as f:f.write((json.dumps(reportout,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in reportout.items()if k not in('checks','checked_source_and_retained_metadata','worker_conservation','root_conservation')},sort_keys=True))
