"""Fictional resources and in-memory byte streams only."""
import copy,hashlib,json
from pathlib import Path
P=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-independent-actual-procedure-v1')
ns={};exec(compile((P/'checks.py').read_bytes(),'<pure-review-checks>','exec'),ns)
G=2**30
def mem(second,head=12*G,oom=0):
 return {'utc':f'2030-01-01T00:00:{second:02d}+00:00','host_total_bytes':16*G,'host_available_bytes':14*G,
  'cgroups':[{'path':'/sys/fs/cgroup','usage_bytes':16*G-head,'limits_bytes':{'memory.max':16*G,'memory.high':None},'events':{'oom':oom,'oom_kill':0}}],
  'effective_headroom_bytes':head,'scope':'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable'}
def fixture():
 r={k:None for k in ns['RECEIPT_KEYS']};r.update(schema=1,started_utc='2030-01-01T00:00:00+00:00',finished_utc='2030-01-01T00:00:09+00:00',
  proof_acceptance=False,full_port_complete=False,status='command_passed_not_proof_accepted',exit_code=0,failure=None,
  policy={'timeout_seconds':600,'rss_cap_bytes':2*G,'reserve_bytes':7*G,'sampling_seconds':0.1,'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap','warning':'sampling is not an allocation reservation or hard cgroup limit'},
  elapsed_seconds=9.1,children_peak_rss_kib=100,children_peak_scope='Linux cumulative child rusage for this runner process',
  leader={'pid':100,'pgrp':100,'ppid':90,'start_ticks':10,'rss_bytes':0,'state':'R'},minimum_headroom_bytes=11*G,sampled_peak_group_rss_bytes=1000)
 q={k:copy.deepcopy(r[k]) for k in ns['REQUEST_KEYS']};q.update(status='not_started',exit_code=None,failure=None)
 s=[{'memory':mem(3,11*G),'members':[dict(r['leader'],rss_bytes=1000)],'elapsed_seconds':3.0}]
 return [r,q,mem(1),s,mem(8)]
cases=[]
def check(name,fn,refuse=False):
 try:fn()
 except (ValueError,TypeError,KeyError,AssertionError):assert refuse,name
 else:assert not refuse,name
 cases.append({'name':name,'kind':'refusal' if refuse else 'positive'})
def run(change=None):
 v=fixture()
 if change:change(v)
 return ns['validate_resources'](*v)
check('valid sampled resource fixture',run)
check('empty samples remain valid',lambda:run(lambda v:(v[3].clear(),v[0].update(minimum_headroom_bytes=12*G,sampled_peak_group_rss_bytes=0))))
check('final below reserve not invented into source minimum',lambda:run(lambda v:v.__setitem__(4,mem(8,5*G))))
for name,change in {
 'boolean receipt zero':lambda v:v[0].update(exit_code=False),
 'extra receipt stop field':lambda v:v[0].update(stop_action={}),
 'missing request input field':lambda v:v[1].pop('inputs'),
 'request command substitution':lambda v:v[1].update(command=['wrong']),
 'policy boolean cap':lambda v:v[0]['policy'].update(rss_cap_bytes=True),
 'memory effective value falsified':lambda v:v[2].update(effective_headroom_bytes=13*G),
 'boolean host available':lambda v:v[2].update(host_available_bytes=True),
 'admission insufficient':lambda v:v.__setitem__(2,mem(1,8*G)),
 'sample reserve insufficient':lambda v:v[3][0].update(memory=mem(3,6*G)),
 'OOM increase':lambda v:v.__setitem__(4,mem(8,12*G,1)),
 'final ancestry changed':lambda v:v[4]['cgroups'][0].update(path='/sys/fs/cgroup/other'),
 'sample ancestry changed':lambda v:v[3][0]['memory']['cgroups'][0].update(path='/sys/fs/cgroup/other'),
 'duplicate cgroup label':lambda v:v[2]['cgroups'].append(copy.deepcopy(v[2]['cgroups'][0])),
 'sample group escaped':lambda v:v[3][0]['members'][0].update(pgrp=101),
 'duplicate sample PID':lambda v:v[3][0]['members'].append(copy.deepcopy(v[3][0]['members'][0])),
 'invalid member state':lambda v:v[3][0]['members'][0].update(state='!'),
 'sample cap exceeded':lambda v:v[3][0]['members'][0].update(rss_bytes=2*G+1),
 'false minimum summary':lambda v:v[0].update(minimum_headroom_bytes=12*G),
 'false peak summary':lambda v:v[0].update(sampled_peak_group_rss_bytes=1001),
 'sample beyond receipt elapsed':lambda v:v[3][0].update(elapsed_seconds=10),
 'sample timeout exceeded':lambda v:(v[0].update(elapsed_seconds=700),v[3][0].update(elapsed_seconds=601)),
 'sample nonfinite elapsed':lambda v:v[3][0].update(elapsed_seconds=float('inf')),
 'sample before admission UTC':lambda v:v[3][0].update(memory=mem(0,11*G)),
 'negative event':lambda v:v[2]['cgroups'][0]['events'].update(oom=-1),
}.items():check(name,lambda change=change:run(change),True)
def streams(change=None):
 data=[b'abc',b'def'];whole=b''.join(data)
 a={'bytes':len(whole),'sha256':hashlib.sha256(whole).hexdigest()}
 parts=[{'index':i,'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest()} for i,d in enumerate(data)]
 args=[[whole],[[d] for d in data],a,parts]
 if change:change(args)
 return ns['verify_streams'](*args)
check('whole and ordered parts reproduce',streams)
check('different chunk boundaries preserve byte identity',lambda:streams(lambda v:(v.__setitem__(0,[b'ab',b'cdef']),v.__setitem__(1,[[b'a',b'bc'],[b'de',b'f']]))))
for name,change in {
 'whole corrupted':lambda v:v.__setitem__(0,[b'abcdef!']),
 'part corrupted':lambda v:v[1].__setitem__(0,[b'ab!']),
 'part order swapped':lambda v:v[1].reverse(),
 'extra part':lambda v:v[1].append([b'x']),
 'missing part':lambda v:v[1].pop(),
 'boolean part index':lambda v:v[3][0].update(index=False),
 'boolean part bytes':lambda v:v[3][0].update(bytes=True),
 'false whole SHA':lambda v:v[2].update(sha256='a'*64),
 'false part SHA':lambda v:v[3][0].update(sha256='b'*64),
 'nonbinary chunk':lambda v:v.__setitem__(0,['abcdef']),
 'unbounded chunk':lambda v:v.__setitem__(0,[b'x'*(2**20+1)]),
}.items():check(name,lambda change=change:streams(change),True)
result={'schema':'hol_success_portable_independent_actual_procedure_pure_checks_v1','cases':cases,
 'counts':{kind:sum(v['kind']==kind for v in cases) for kind in ('positive','refusal')},'total':len(cases),
 'fictional_only':True,'actual_archive_parts_process_resources_or_toolchain_read':False,'proof_acceptance':False,'full_port_complete':False}
with (P/'pure-results.json').open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:result[k] for k in ('counts','total','fictional_only','proof_acceptance','full_port_complete')},sort_keys=True))
