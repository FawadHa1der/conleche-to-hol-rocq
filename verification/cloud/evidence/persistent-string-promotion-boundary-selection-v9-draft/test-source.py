"""Pure selection refusals/conservation plus bounded retained-metadata derivation."""
import copy,hashlib,json
from pathlib import Path
D=Path(__file__).parent;source=D/'assemble-v3.py';raw=source.read_bytes();ns={'__name__':'_selection_source_test','__file__':str(source)};exec(compile(raw,str(source),'exec'),ns)
checks=[]
def ok(value,label):
 if not value:raise ValueError(label)
 checks.append(label)
def refuses(fn,label):
 try:fn()
 except (ValueError,TypeError,KeyError):checks.append(label)
 else:raise ValueError('accepted invalid fixture '+label)
for rawjson in ('{"a":1,"a":2}','[NaN]','[Infinity]','[1e999]'):
 refuses(lambda rawjson=rawjson:ns['strict'](rawjson),'strict JSON rejects '+rawjson)
ok(ns['strict']('{"a":1,"b":null}')=={'a':1,'b':None},'strict JSON preserves primitive integer and genuine null')
for v in ({'path':'relative','sha256':'a'*64},{'path':'/x/../y','sha256':'a'*64},{'path':'/x','sha256':None},{'path':'/x','sha256':'a'*63},{'path':'/x','sha256':'a'*64,'extra':True}):
 refuses(lambda v=v:ns['descriptor'](v),'malformed descriptor '+repr(v))
for (p,h),q in ns['PROJECT'].items():
 ok(ns['project'](p,h)==q,'exact historical projection '+h[:8])
 ok(ns['project'](p,'f'*64)==p,'different digest has no projection '+h[:8])
 ok(ns['project'](p+'.other',h)==p+'.other','different path has no projection '+h[:8])
ok(ns['project'](ns['POOL'],ns['CURRENT_POOL'])==ns['POOL'],'new809b canonical source remains physical')
ok(ns['project'](ns['LOOP'],ns['CURRENT_LOOP'])==ns['LOOP'],'new9b loop remains physical')
need=ns['need'];m=ns['Metadata']();base=m.doc(ns['BASE']);old=m.doc(ns['OLD_HISTORY']);prefix=m.doc(ns['PREFIX']);vectors=m.doc(ns['VECTORS']);peer=m.doc(ns['PREFIX_PEER'])
jobs,leaders,controls=ns['derive_history'](m,base,old,prefix,vectors,peer)
ok((len(jobs),len(leaders),len(controls))==(11,585,59),'actual retained complete vectors rederived')
ok(ns['same'](jobs[:7],base['post_disposition_jobs']),'all prior seven job fields bytefield-equivalent')
ok(jobs[3]['session_id']is None and prefix['issuer']=='source_candidate'and prefix['all_jobs_since_disposition_listed']is False,'genuine null and incomplete original source flags unchanged')
ok(599 not in controls,'recorded shared service excluded from exact control vector')
for label,alter in [('root impersonation',lambda p:p.update(issuer='root')),('false original completeness replacement',lambda p:p.update(all_jobs_since_disposition_listed=True)),('null rewritten',lambda p:p['jobs'][3].update(session_id=0)),('prior old job modified',lambda p:p['jobs'][0].update(actual_command_count=2)),('new receipt omission',lambda p:p['jobs'][7]['receipt_refs'].pop())]:
 p=copy.deepcopy(prefix);alter(p);refuses(lambda p=p:ns['derive_history'](m,base,old,p,vectors,peer),label)
v=copy.deepcopy(vectors);v['leaders'][-1]['start_ticks']+=1;refuses(lambda:ns['derive_history'](m,base,old,prefix,v,peer),'last leader identity mismatch')
v=copy.deepcopy(vectors);v['required_absent_pids'].append(599);refuses(lambda:ns['derive_history'](m,base,old,prefix,v,peer),'extra service control rejected')
small={'/fictional/a':'a'*64};pins,projection=ns['merge']([('one',small),('repeat',small)]);ok(pins==small and not projection,'identical declared pin merge')
refuses(lambda:ns['merge']([('one',small),('conflict',{'/fictional/a':'b'*64})]),'conflicting physical hash rejected')
items={f'/fictional/{i}':'a'*64 for i in range(16383)};ok(len(ns['merge']([('max',items)])[0])==16383,'16383 original leaves reserve one generated history slot')
items['/fictional/extra']='a'*64;refuses(lambda:ns['merge']([('overflow',items)]),'16384 original leaves rejected before generated history')
refuses(lambda:ns['build'](json.loads((D/'configuration.pending.json').read_bytes())),'unresolved real source review descriptors block final assembly')
ok(ns['MAX_METADATA']==16*2**20 and ns['MAX_LEAF']==256*2**20 and ns['MAX_TOTAL']==2*2**30,'all byte caps unchanged')
ok(ns['MAX_FILES']==16384,'only authorized finite file ceiling increased')
ok(ns['same'](True,1)is False and ns['same'](False,0)is False,'typed field equivalence rejects booleans as integers')
report={'schema':'persistent_string_promotion_selection_v9_source_checks_v1','source':{'path':str(source),'sha256':hashlib.sha256(raw).hexdigest()},'check_count':len(checks),'checks':checks,'checked_retained_metadata':m.checked,'actual_final_binding_created':False,'native_payloads_read':False,'actual_prepare_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with(D/'source-checks.json').open('xb')as f:f.write(b)
print(json.dumps({'check_count':len(checks),'report_sha256':hashlib.sha256(b).hexdigest(),'source_sha256':hashlib.sha256(raw).hexdigest(),'retained_metadata_reads':len(m.checked),'final_assembly_executed':False,'payload_reads':False},sort_keys=True))
