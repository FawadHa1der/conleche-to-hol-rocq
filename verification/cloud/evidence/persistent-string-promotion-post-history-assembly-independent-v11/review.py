"""Independent source/finite JSON metadata review. Never execute main or --issue."""
import ast,copy,datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-post-history-assembly-source-v11';H=Path(__file__).parent
checked={};checks=[]
def need(v,m):
 if not v:raise ValueError(m)
def check(v,m):need(v,m);checks.append(m)
def raw(p,h=None):
 p=Path(p);need(p.suffix in ('.json','.py','.txt'),'source or finite JSON metadata only')
 need(p.is_absolute()and p.resolve(strict=True)==p,'canonical metadata path')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1,'single-link regular source/metadata')
 b=p.read_bytes();a=p.lstat();need(all(getattr(a,k)==getattr(s,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'metadata unchanged')
 d=hashlib.sha256(b).hexdigest();need(h is None or h==d,'pinned metadata/source digest');checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
source=raw(A/'assemble.py','ccf0a21294ea3b0015dcf18fe5f6a2a2036b4b2bbfbedb1cfa850a1b225cdd46');tree=ast.parse(source)
template=doc(A/'command-template.json','91d9c5fdc2ebc97bf81ff9e1bcd6444f2127ab11cf9a479372cb1212e3e46a24')
author=doc(A/'source-checks.json','09feb218757b45393befe745016fb2ad22a571a4c5f40ac0aabbc9224b4fd6fc')
raw(A/'test_source.py');doc(A/'test-tool-collection.json')
check(author['check_count']==22 and author['fictional_mutation_checks']==20 and author['metadata_reader_cache_entries']==130,'author22 checks scope inspected')
check(author['actual_root_history_issued']is False and author['destination_probed_or_created']is False and author['original_payload_maps_dereferenced']is False,'author source-only scope retained')
loader=template['exact_loader'];loader_bytes=raw(loader['path'],loader['sha256'])
check(loader['sha256']=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'and len(loader_bytes)==2394,'exact2394-byte pinned loader')
expected=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c',loader_bytes.decode(),str(A/'assemble.py'),'ccf0a21294ea3b0015dcf18fe5f6a2a2036b4b2bbfbedb1cfa850a1b225cdd46','--issue']
check(template['argv']==expected and template['cwd']==str(R),'exact8argv dispatch forwards sole --issue argument')
dest=E/'persistent-string-promotion-post-history-root-v11'
check(template['output_directory']==str(dest)and template['output_paths']==[str(dest/'post-disposition-history.json'),str(dest/'issuance-metadata.json')],'exact exclusive root destinations declared')
check(template['root_execution_authorized_by_source_packet']is False and template['actual_root_history_issued']is False,'template itself grants no execution authority')
functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
check(set(functions)==set('need ref encoded digest same utc false read validate prospective main'.split()),'closed assembler definition set')
main=ast.get_source_segment(source.decode(),functions['main']);prospective=ast.get_source_segment(source.decode(),functions['prospective']);validate=ast.get_source_segment(source.decode(),functions['validate'])
check("sys.argv[1:]==['--issue']"in main and 'sys.flags.isolated' in main and 'sys.flags.ignore_environment' in main and 'sys.dont_write_bytecode' in main,'explicit isolated root-only issuance entry')
check(main.index('record=prospective(')<main.index('not DEST.exists()')<main.index('DEST.mkdir()')<main.index("path.open('xb')"),'complete metadata validation precedes exclusive writes')
check(all(x not in validate+prospective for x in ('read_bytes','write_text','write_bytes','.open(','.mkdir(','.exists(','.lstat(')),'pure validate/prospective use supplied reader only')
# Initialize only constants and definitions; guarded main is omitted entirely.
safe=[n for n in tree.body if not isinstance(n,ast.If)]
check(len(tree.body)-len(safe)==1 and isinstance(tree.body[-1],ast.If),'only guarded main removed')
ns={'__name__':'independent_source_review','__file__':str(A/'assemble.py')};exec(compile(ast.Module(body=safe,type_ignores=[]),str(A/'assemble.py'),'exec'),ns)
cache={}
for p,h in author['checked_metadata_files'].items():
 need(Path(p).suffix=='.json','finite JSON metadata only');cache[(p,h)]=doc(p,h)
check(len(cache)==130,'all130 declared JSON metadata files independently rehashed')
def reader(p,h):return copy.deepcopy(cache[(str(p),h)])
base,jobs,controls,disposition=ns['validate'](reader)
check(jobs[:5]==base['jobs']and len(jobs)==7 and [j['session_id']for j in jobs]==[72360,87689,35992,None,46479,73700,64642],'five unchanged old jobs plus two exact actual jobs')
check(jobs[3]['session_id']is None,'real historical null session remains null')
check(set(jobs[-2])==set(jobs[-1])==ns['JOB_KEYS'] and len(ns['JOB_KEYS'])==13,'closed13-field new job records')
check(jobs[-2]['role']=='ordinary_proof_or_audit'and jobs[-2]['exit_code']==1 and jobs[-2]['actual_command_count']==len(jobs[-2]['receipt_refs'])==115,'complete failed73700 job and115 receipts')
check(jobs[-2]['preservation']=={'path':str(ns['DISPOSITION']),'sha256':ns['DISPOSITION_SHA']}and ns['DISPOSITION_SHA']=='91fe0ac244407fd4b30335547efe76a3a179f20ec7f95d27897452856f1c6e79','exact finalized preserved failure authority')
check(jobs[-1]['role']=='whole_failed_generation_preservation'and jobs[-1]['exit_code']==0 and jobs[-1]['actual_command_count']==len(jobs[-1]['receipt_refs'])==1 and jobs[-1]['preservation']is None,'exact successful64642 archive job')
pre=reader(ns['PRE'],ns['PRE_SHA']);delta=reader(ns['DELTA'],ns['DELTA_SHA'])
check(len(pre['prior_leaders'])==351 and len(pre['new_leaders'])==115 and pre['leaders']==pre['prior_leaders']+pre['new_leaders'],'retained351plus115 failed leaders')
new_receipts=[reader(r['path'],r['sha256'])for r in jobs[-2]['receipt_refs']]
ar=reader(**{'p':jobs[-1]['receipt_refs'][0]['path'],'h':jobs[-1]['receipt_refs'][0]['sha256']})
check(delta['leaders']==pre['prior_leaders']+[r['leader']for r in new_receipts]+[ar['leader']]and len(delta['leaders'])==len({x['pid']for x in delta['leaders']})==467,'independent entire467 ordered leader reconstruction')
check(controls==sorted(set(base['all_known_control_pids'])|set(jobs[-2]['control_pids'])|set(jobs[-1]['control_pids']))==delta['required_absent_pids']and len(controls)==42,'independent entire42 control union')
check(jobs[-2]['control_pids']==[105111,105113,105114,105115,105205]and jobs[-1]['control_pids']==[109912,109914,109915,109916]and 599 not in controls,'exact per-attempt controls including producer exclude shared599')
check(new_receipts[-1]['exit_code']==-15 and type(new_receipts[-1]['exit_code'])is int and new_receipts[-1]['stop_action']==[{'pid':105627,'signal':15,'start_ticks':3927349}],'raw stopped receipt/signal preserved without normalization')
record=ns['prospective'](reader,disposition['recorded_utc'])
check(set(record)==ns['HISTORY_KEYS']and record['root_disposition']==base['root_disposition']and record['jobs']==jobs and record['all_known_control_pids']==controls,'prospective exact existing history schema retained in memory only')
check(record['proof_acceptance']is False and record['full_port_complete']is False and record['all_jobs_since_disposition_listed']is record['all_command_receipts_listed']is True,'prospective finite enumeration flags without proof acceptance')
def reject(label,path,mutate):
 amended=copy.deepcopy(cache);keys=[k for k in amended if k[0]==str(path)];need(len(keys)==1,'unique selected fixture metadata');mutate(amended[keys[0]])
 try:ns['validate'](lambda p,h:copy.deepcopy(amended[(str(p),h)]))
 except (ValueError,KeyError,TypeError,IndexError):checks.append('reject '+label)
 else:raise ValueError('invalid fixture admitted '+label)
reject('extra old job',ns['BASE'],lambda x:x['jobs'].append(copy.deepcopy(x['jobs'][0])))
reject('changed original null session',ns['BASE'],lambda x:x['jobs'][3].update(session_id=0))
reject('wrong original root issuer',ns['BASE'],lambda x:x.update(issuer='peer'))
reject('incomplete declared prior history',ns['BASE'],lambda x:x.update(all_jobs_since_disposition_listed=False))
reject('duplicated failed receipt',ns['PRE'],lambda x:x['command_receipts'].__setitem__(0,copy.deepcopy(x['command_receipts'][1])))
reject('missing producer control',ns['PRE'],lambda x:x['new_controls'].remove(105205))
reject('wrong archive union leader',ns['DELTA'],lambda x:x['new_leaders'][0].update(pid=999999))
reject('archive peer mismatch',ns['PEER'],lambda x:x.update(preservation_collections=[]))
reject('unpreserved failed source',ns['DISPOSITION'],lambda x:x.update(whole_generation_preserved=False))
reject('proof acceptance uplift',ns['DISPOSITION'],lambda x:x.update(proof_acceptance=True))
reject('failed artifact reusable',ns['DISPOSITION'],lambda x:x.update(usable_as_origin=True))
reject('unsupported collection schema',ns['FRAGMENT'],lambda x:x.update(collection_schema='promotion_generation4_preservation_actual_tool_terminal_collection_v1'))
reject('wrong archive receipt hash',ns['FRAGMENT'],lambda x:x['receipt_refs'][0].update(sha256='0'*64))
reject('raw stopped exit boolean',jobs[-2]['receipt_refs'][-1]['path'],lambda x:x.update(exit_code=True))
reject('raw stopped leader missing parent',jobs[-2]['receipt_refs'][-1]['path'],lambda x:x['leader'].update(ppid=1))
reject('archived job ordered before proof finish',jobs[-1]['outcome']['path'],lambda x:x.update(started_utc='2026-12-10T00:00:00+00:00'))
try:ns['prospective'](reader,'2026-12-10T00:00:00+00:00')
except ValueError:checks.append('reject prospective issuance before finalized preservation')
else:raise ValueError('pre-disposition history admitted')
raw(Path(__file__))
result={'schema':'persistent_string_promotion_v11_history_assembly_independent_source_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'checked_files':checked,'source':template['source'],'command_template':{'path':str(A/'command-template.json'),'sha256':checked[str(A/'command-template.json')]},'complete_job_count':7,'complete_historical_leaders':467,'complete_known_controls':42,'metadata_files_independently_hashed':130,'fictional_rejection_checks':17,'actual_root_history_issued':False,'destination_probed_or_created':False,'runtime_payload_maps_dereferenced':False,'archive_or_process_reads':False,'root_execution_authorized_by_peer':False,'proof_acceptance':False,'full_port_complete':False,'scope':'Source, exact8argv loader dispatch and finite130 JSON metadata validation only. Pure in-memory prospective assembly/negative fixtures do not issue root authority or validate a live boundary. Root must explicitly execute --issue after clearance; future complete V11 operational validation remains separate.'}
p=H/'review.json';b=(json.dumps(result,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();p.open('xb').write(b)
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'metadata_files':130,'actual_root_history_issued':False,'full_port_complete':False},sort_keys=True))
