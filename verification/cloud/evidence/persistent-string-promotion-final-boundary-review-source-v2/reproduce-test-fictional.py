"""Source-only unit protocols. Fictional buffers/tool returns are not actual boundary evidence."""
import ast,copy,hashlib,json,shlex,stat,types
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-source-v2')
SOURCE_SHA='af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b'
raw=(H/'review.py').read_bytes();assert hashlib.sha256(raw).hexdigest()==SOURCE_SHA
n={'__name__':'_fictional_review','__file__':str(H/'review.py')};exec(compile(raw,str(H/'review.py'),'exec'),n)
m,h,checked,source_raw=n['load_sources']();_,_,recovery,legacy=m['collector']['load_sources']()
cases=[]
def test(name,accepted,fn,needle=None):
 try:fn()
 except (ValueError,AssertionError,TypeError,KeyError)as error:
  if accepted or (needle is not None and needle not in str(error)):raise
  cases.append({'name':name,'accepted':False,'error_type':type(error).__name__,'error':str(error)})
 else:
  assert accepted,name+' unexpectedly accepted';cases.append({'name':name,'accepted':True})
def require(v):assert v

def collection(template,activation_sha,outcome,schema):
 argv=list(template['argv']);argv[-1]=activation_sha
 args={'cmd':shlex.join(argv),'workdir':str(n['ROOT']),'max_output_tokens':10000,'yield_time_ms':1000}
 result={'chunk_id':'fictional','wall_time_seconds':0.5,'original_token_count':100,'output':n['envelope'](outcome).decode(),'exit_code':0}
 start={'tool':'exec_command','arguments':args,'tool_result':result}
 return {'schema':schema,'recorded_utc':'2030-01-01T01:00:04+00:00','session_id':None,**copy.deepcopy(start),'start':copy.deepcopy(start),'collections':[],
  'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}

def capsule():
 fields={k:None for k in n['CAPSULE_FIELDS'].split()};fields.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',recorded_utc='2030-01-01T01:00:05+00:00',
  source=n['ref'](n['SELF'],SOURCE_SHA),root_source_review=n['ref'](n['ROOT_REVIEW'],'1'*64),all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True,proof_acceptance=False,full_port_complete=False)
 pins={str(p):d for p,d in n['SOURCES'].values()};pins.update(n['BOOTSTRAP_SOURCES']);pins.update(n['REQUIRED_CONTROL_PINS'])
 for name in 'original_binding original_preparation preparation_collection preparation_outcome scan_activation scan_collection scan_outcome scan_raw final_absence'.split():fields[name]=n['ref'](H/('fictional-'+name+'.json'),'3'*64)
 for name in 'source root_source_review original_binding original_preparation preparation_collection preparation_outcome scan_activation scan_collection scan_outcome scan_raw final_absence'.split():pins[fields[name]['path']]=fields[name]['sha256']
 pins[str(n['ROOT_PREPARATION_ACCEPTANCE'])]='4'*64;fields['input_refs']=pins;return fields
c=capsule();p=n['capsule_pins'](c,'2'*64,SOURCE_SHA,m)
test('capsule map adds only its own authenticated descriptor without mutating declaration',True,lambda:require(p=={**c['input_refs'],str(n['CAPSULE']):'2'*64}and str(n['CAPSULE'])not in c['input_refs']))
for key in 'all_relevant_controls_listed no_intervening_command_jobs actual_review_authorized'.split():
 for wrong in (False,1):
  cc=copy.deepcopy(c);cc[key]=wrong;test('capsule literal assertion '+key+repr(wrong),False,lambda cc=cc:n['capsule_pins'](cc,'2'*64,SOURCE_SHA,m))
for path in (n['CAPSULE'],n['REPORT'],n['GATE'],n['OUT']/'future-observation.json'):
 cc=copy.deepcopy(c);cc['input_refs'][str(path)]='1'*64;test('capsule cycle/future output '+path.name,False,lambda cc=cc:n['capsule_pins'](cc,'2'*64,SOURCE_SHA,m))
for path in [*n['BOOTSTRAP_SOURCES'],*n['REQUIRED_CONTROL_PINS'],str(n['SOURCES']['preparation'][0])]:
 cc=copy.deepcopy(c);del cc['input_refs'][path];test('capsule requires explicit '+Path(path).name,False,lambda cc=cc:n['capsule_pins'](cc,'2'*64,SOURCE_SHA,m))
review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'checked_files':{str(n['SELF']):SOURCE_SHA,**{str(p):d for p,d in n['SOURCES'].values()},**n['BOOTSTRAP_SOURCES']}}
test('root source clearance exact implementation closure',True,lambda:n['source_clearance'](review,SOURCE_SHA,p,m))
for key,val in [('execution_authorization',True),('compiler_launch_authorized',True),('full_port_complete',0),('proof_acceptance',1),('blocking_findings',['block'])]:
 rr=copy.deepcopy(review);rr[key]=val;test('source clearance rejects '+key,False,lambda rr=rr:n['source_clearance'](rr,SOURCE_SHA,p,m))
small={str(H/'fictional-leaf'):b'hello\n'};pins={p:n['sha'](b)for p,b in small.items()};ret=n['Retained'](pins,small,m['post']['strict_json']);desc=n['ref'](next(iter(small)),next(iter(pins.values())))
test('retained exact bytes',True,lambda:require(ret.raw(desc)==b'hello\n'))
wrong={**desc,'sha256':'0'*64};test('retained digest not map-bound',False,lambda:ret.raw(wrong))
small[next(iter(small))]=b'changed';test('retained bytes changed after capture',False,lambda:ret.raw(desc))

out={'fictional':True,'proof_acceptance':False,'full_port_complete':False};schema='fictional_actual_collection_protocol';template=m['preparation_template'];col=collection(template,'4'*64,out,schema)
checkcol=lambda v:n['actual_collection'](v,schema,template,'4'*64,out,m['post'])
test('full unchanged tool predicate accepts fictional synchronous terminal without session/polls',True,lambda:checkcol(col))
for name,mutate in [
 ('missing actual exit',lambda x:x['start']['tool_result'].pop('exit_code')),
 ('bool exit',lambda x:x['start']['tool_result'].__setitem__('exit_code',False)),
 ('truncated stdout',lambda x:x['start']['tool_result'].__setitem__('output','')),
 ('collected argv cannot authorize altered command',lambda x:x['start']['arguments'].__setitem__('cmd','true')),
 ('wrong schema',lambda x:x.__setitem__('schema','wrong')),
 ('invented session',lambda x:x.__setitem__('session_id',1)),
 ('persisted exit cannot replace actual return',lambda x:x.__setitem__('exit_code',0)),
 ('false terminal assertion',lambda x:x.__setitem__('direct_tool_terminal_collected',False))]:
 cc=copy.deepcopy(col);mutate(cc);test('tool collection '+name,False,lambda cc=cc:checkcol(cc))

# A small two-leaf model exercises the root preparation envelope, journals and identity protocol.
# Only census constants and fixed descriptor hashes are fictionalized; no full prepare claim is made.
def preparation_fixture():
 mm=dict(m);pp=dict(m['preparation']);mm['preparation']=pp;buf={}
 def add(path,value,encoded=False):
  raw=value if encoded else n['encode'](value);buf[str(path)]=raw;return n['ref'](path,n['sha'](raw))
 def identity(path):return {'mode':stat.S_IFREG|0o644,'uid':1000,'gid':1000,'dev':7,'ino':int(hashlib.sha256(path.encode()).hexdigest()[:8],16),'nlink':1,'size':len(buf[path]),'mtime_ns':42,'ctime_ns':42}
 def observation(path,digest):return {'path':path,'expected_sha256':digest,'bytes_observed':len(buf[path]),'observed_sha256':digest,'completed':True,'identity':identity(path),
  'ancestors':{str(x):{'mode':stat.S_IFDIR|0o755,'dev':7,'ino':int(hashlib.sha256(str(x).encode()).hexdigest()[:8],16),'nlink':2}for x in Path(path).parents},'error':None}
 leaves=[add(H/'fictional-a',b'a\n',True),add(H/'fictional-b',b'bb\n',True)];leafpins={x['path']:x['sha256']for x in leaves}
 for key in ('preparation','builder'):add(n['SOURCES'][key][0],source_raw[str(n['SOURCES'][key][0])],True)
 br={'issuer':'root','recorded_utc':'2030-01-01T00:00:00+00:00','source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'checked_files':{str(pp['MATERIALIZER']):n['SOURCES']['builder'][1]}}
 brref=add(pp['MATERIALIZER_REVIEW'],br);pp['MATERIALIZER_REVIEW_SHA']=brref['sha256']
 rr=copy.deepcopy(br);rr['checked_files'].update({str(pp['SELF']):n['SOURCES']['preparation'][1],str(pp['MATERIALIZER_REVIEW']):brref['sha256']});rrref=add(pp['RUNNER_REVIEW'],rr)
 binding={k:None for k in pp['BINDING_FIELDS'].split()};binding.update(schema='persistent_string_promotion_v8_boundary_bindings_v1',issuer='root',recorded_utc='2030-01-01T00:00:00+00:00',input_refs=leafpins,proof_acceptance=False,full_port_complete=False)
 bindingref=add(pp['BINDING'],binding);pp['BINDING_SHA']=bindingref['sha256'];pp['EXPECTED_FILES']=2;pp['EXPECTED_BYTES']=5
 history={'fictional':True};hr=add(pp['DEST']/'post-disposition-history.json',history)
 prepared={k:None for k in pp['PREPARATION_FIELDS'].split()};prepared.update(schema='persistent_string_promotion_v8_boundary_preparation_v1',history=history,history_ref=hr,complete_input_refs={**leafpins,hr['path']:hr['sha256']})
 pr=add(pp['DEST']/'preparation-result.json',prepared)
 req={'schema':'persistent_string_promotion_boundary_preparation_root_disposition_v1','issuer':'root','issued_utc':'2030-01-01T00:00:01+00:00','source':n['source_ref']('preparation'),'binding':bindingref,'materializer':n['source_ref']('builder'),'materializer_root_source_review':brref,'runner_root_source_review':rrref,'proof_acceptance':False,'full_port_complete':False};rq=add(pp['REQUEST'],req)
 args=[str(pp['SELF']),n['SOURCES']['preparation'][1],rq['sha256']]
 inv={p:{'path':p,'expected_sha256':d,'identity':identity(p),'ancestors':observation(p,d)['ancestors']}for p,d in leafpins.items()}
 files={'source_arguments':add(pp['ATTEMPT']/'source-arguments.json',{'argv':args,'source':n['source_ref']('preparation'),'bootstrap_source_observation':observation(str(pp['SELF']),n['SOURCES']['preparation'][1]),'proof_acceptance':False,'full_port_complete':False}),
 'declared_input_refs':add(pp['ATTEMPT']/'declared-input-refs.json',leafpins),'inventory':add(pp['ATTEMPT']/'input-inventory.json',inv),
 'metadata_capture':add(pp['ATTEMPT']/'metadata-capture.json',[observation(x['path'],x['sha256'])for x in [n['source_ref']('preparation'),rq,rrref,brref,bindingref,n['source_ref']('builder')]]),'history':hr,'preparation_result':pr,
 'checked_input_refs':add(pp['ATTEMPT']/'checked-input-refs.json',leafpins)}
 rows=b''.join(n['envelope'](observation(p,d))for p,d in sorted(leafpins.items()))
 for key in ('first-pass.jsonl','second-pass.jsonl'):files[key]=add(pp['ATTEMPT']/key,rows,True)
 outcome={'schema':'persistent_string_promotion_boundary_preparation_outcome_v1','started_utc':'2030-01-01T00:00:02+00:00','finished_utc':'2030-01-01T01:00:03+00:00','source_arguments':args,'root_request':rq,'declared_input_refs':files['declared_input_refs'],'captured_input_count':2,'captured_input_bytes':5,'second_full_read_count':2,'final_identity_check_count':2,'full_production_prepare_returned':True,'fixed_outputs_complete':True,'files':files,'error':None,'traceback':None,'failure_observation':None,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 oref=add(mm['preparation_contract']['outcome_path'],n['envelope'](outcome),True)
 co=collection(mm['preparation_template'],rq['sha256'],outcome,mm['preparation_contract']['collection_schema']);cref=add(mm['preparation_contract']['collection_path'],co)
 cap={'original_binding':bindingref,'original_preparation':pr,'preparation_outcome':oref,'preparation_collection':cref,'recorded_utc':'2030-01-01T01:00:06+00:00'}
 acceptance={k:None for k in n['PREPARATION_ACCEPTANCE_FIELDS'].split()}
 acceptance.update(schema='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2',issuer='root',recorded_utc='2030-01-01T01:00:05+00:00',checked_files={x['path']:x['sha256']for x in [pr,hr,cref]},preparation_result=pr,history=hr,tool_terminal_collection=cref,actual_tool_session=co['session_id'],actual_tool_terminal_exit_code=0,input_count=2,input_bytes_per_pass=5,complete_input_count_with_history=3)
 for k in ('actual_tool_terminal_collected','actual_full_preparation_accepted','exact_reviewed_dispatch_and_full_collection_verified','both_complete_input_pass_journals_verified'):acceptance[k]=True
 for k in ('independent_actual_boundary_review_accepted','independent_physical_reread_performed_by_root_metadata_helper','current_process_absence_observed','ordinary_proof_or_audit_command_job_created','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):acceptance[k]=False
 add(n['ROOT_PREPARATION_ACCEPTANCE'],acceptance)
 retained=n['Retained']({p:n['sha'](b)for p,b in buf.items()},buf,m['post']['strict_json'])
 return cap,retained,mm,{p:identity(p)for p in leafpins}
f=preparation_fixture();test('fictional complete root preparation/journal/identity protocol',True,lambda:n['verify_preparation'](*f))
for name,alter in [
 ('original root leaf identity changed',lambda f:f[3][next(iter(f[3]))].__setitem__('ino',0)),
 ('complete original selection preserved',lambda f:f[1].pins.pop(next(iter(f[3])))),
 ('fixed root outcome bytes rehashed',lambda f:f[1].buffers.__setitem__(f[0]['preparation_outcome']['path'],b'{}\n'))]:
 f=preparation_fixture();alter(f);test('preparation '+name,False,lambda f=f:n['verify_preparation'](*f))

# Call the exact scan reviewer with fictional 236/20 append-order vectors and actual pure V6/V8 predicates.
def scan_fixture(change=None):
 buf={};colmod=m['collector']
 def add(path,value):
  raw=n['envelope'](value);buf[str(path)]=raw;return n['ref'](path,n['sha'](raw))
 leaders=[{'pid':210000+i,'pgrp':210000+i,'ppid':20000+i%20,'rss_bytes':0,'start_ticks':100+i,'state':'S'}for i in range(234)]
 leaders.extend([{'pid':46300,'pgrp':46300,'ppid':20000,'rss_bytes':0,'start_ticks':900,'state':'S'},{'pid':55349,'pgrp':55349,'ppid':20001,'rss_bytes':0,'start_ticks':901,'state':'S'}]);pids=list(range(20000,20020))
 history={'fictional':True};hb=n['encode'](history);hr=n['ref'](colmod['HISTORY'],n['sha'](hb));buf[hr['path']]=hb
 original={'schema':'persistent_string_promotion_v8_boundary_preparation_v1','history':history,'history_ref':hr,'complete_input_refs':{hr['path']:hr['sha256']},'leaders':leaders,'required_absent_pids':pids,'latest_history_utc':'2030-01-01T00:59:00+00:00','post_disposition_sessions':[72360,87689],'archive_representation':{'fictional':True},'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 pr=add(colmod['PREPARED'],original)
 rootreview={'source_review_passed':True,'blocking_findings':[],'checked_files':{str(colmod['SELF']):n['SOURCES']['collector'][1],**colmod['SOURCE_PINS']},'proof_acceptance':False,'full_port_complete':False};rr=add(colmod['ROOT_REVIEW'],rootreview)
 activation={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':'2030-01-01T00:59:59+00:00','source':n['source_ref']('collector'),'root_source_review':rr,'prepared_result':pr,'actual_preparation_accepted':True,'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False};ar=add(colmod['ACTIVATION'],activation)
 tail=['0']*50;tail[0]='S';tail[2]='1';tail[3]='1';tail[19]='1';row={'pid':1,'pgrp':1,'start_ticks':1,'state':'S','raw_stat':'1 (fixture) '+' '.join(tail)+'\n'}
 raw={'started_utc':'2030-01-01T01:00:00+00:00','finished_utc':'2030-01-01T01:00:01+00:00','groups':sorted(x['pgrp']for x in leaders),'observations':[row],'members':[],'errors':[],'disappeared':[]}
 if change:change(raw,original,activation)
 # Rebind changed fictional source records, so refusals arise from semantics rather than stale fixture digests.
 pr=add(colmod['PREPARED'],original);activation['prepared_result']=pr;ar=add(colmod['ACTIVATION'],activation)
 absence={**raw,'schema':colmod['ABSENCE_SCHEMA'],'issuer':'root','leaders':original['leaders'],'required_absent_pids':original['required_absent_pids'],'proof_acceptance':False,'full_port_complete':False}
 rawref=add(colmod['OUT']/'raw-scan.json',raw);absref=add(colmod['OUT']/'root-one-shot-absence.json',absence)
 outcome={'schema':'persistent_string_promotion_final_absence_collector_outcome_v1','issuer':'root','started_utc':'2030-01-01T00:59:59.500000+00:00','finished_utc':'2030-01-01T01:00:02+00:00','source':n['source_ref']('collector'),'root_activation':ar,'prepared_result':pr,'status':'absence_validated_not_proof_accepted','raw_scan_available':True,'raw_scan':raw,'files':{'raw_scan':rawref,'absence':absref},'absence_validated':True,'actual_preparation_revalidated':False,'command_child_spawned':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'error':None,'traceback':None}
 oref=add(colmod['OUT']/'outcome.json',outcome);co=collection(m['scan_template'],ar['sha256'],outcome,n['SCAN_SCHEMA']);cref=add(H/'fictional-scan-collection.json',co)
 cap={'scan_outcome':oref,'scan_collection':cref,'scan_raw':rawref,'final_absence':absref,'scan_activation':ar,'original_preparation':pr,'recorded_utc':'2030-01-01T01:00:05+00:00'}
 # Scan-only unit assumes the separate preparation/acceptance verifier has completed; this is only its chronology stub.
 add(n['ROOT_PREPARATION_ACCEPTANCE'],{'recorded_utc':'2030-01-01T00:59:58+00:00'})
 retained=n['Retained']({p:n['sha'](b)for p,b in buf.items()},buf,m['post']['strict_json']);return cap,original,original,retained,m,h,{'recovery':recovery},legacy,'2030-01-01T01:00:06+00:00'
test('full scan protocol accepts exact unsorted append-order236 vector and full20 controls',True,lambda:n['verify_scan'](*scan_fixture()))
for name,alter in [
 ('missing leader',lambda raw,p,a:p['leaders'].pop()),('missing control',lambda raw,p,a:p['required_absent_pids'].pop()),
 ('bool control',lambda raw,p,a:p['required_absent_pids'].__setitem__(0,True)),('member remains',lambda raw,p,a:raw['members'].append(raw['observations'][0])),
 ('empty observations',lambda raw,p,a:raw.__setitem__('observations',[])),('disappearance',lambda raw,p,a:raw['disappeared'].append(1)),
 ('scan errors',lambda raw,p,a:raw['errors'].append({'error':'fictional'})),('raw stat changed',lambda raw,p,a:raw['observations'][0].__setitem__('start_ticks',2)),
 ('stale activation',lambda raw,p,a:a.__setitem__('issued_utc','2030-01-01T00:00:00+00:00')),
 ('scan before latest history',lambda raw,p,a:p.__setitem__('latest_history_utc','2030-01-01T01:00:00.500000+00:00')),
 ('scan after recorded terminal',lambda raw,p,a:raw.__setitem__('finished_utc','2030-01-01T01:00:05+00:00'))]:
 test('scan refuses '+name,False,lambda alter=alter:n['verify_scan'](*scan_fixture(alter)))

# Contract assertions inspect production calls, not simulated full boundary success.
tree=ast.parse(raw if isinstance(raw,str)else (H/'review.py').read_bytes());functions={x.name:x for x in tree.body if isinstance(x,ast.FunctionDef)}
for name,token in [('replay_preparation',"builder['prepare']"),('verify_scan',"recovery['validate_absence']"),('actual_collection',"post['validate_collection']")]:
 test('production delegates unchanged '+name,True,lambda name=name,token=token:require(token in ast.unparse(functions[name])))
test('no driver materialize/scan/process-spawn invocation',True,lambda:require(not any(isinstance(x,ast.Call)and isinstance(x.func,ast.Attribute)and x.func.attr in ('Popen','run','scan_groups')for x in ast.walk(tree))))
result={'schema':'persistent_string_promotion_final_boundary_review_source_fixtures_v2','source':{'path':str(H/'review.py'),'sha256':SOURCE_SHA},'source_only':True,'fictional_buffers_and_tool_returns_only':True,'actual_capture_or_scan_performed':False,'full_production_boundary_claimed':False,'cases':cases,'passed':len(cases),'positive':sum(x['accepted']for x in cases),'refusal':sum(not x['accepted']for x in cases),'proof_acceptance':False,'full_port_complete':False}
with(H/'fixture-results-reproduction.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:result[k]for k in ('passed','positive','refusal','source_only','full_port_complete')},sort_keys=True))
