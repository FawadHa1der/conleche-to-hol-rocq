"""Build an independent mutation suite from retained fictional fixture definitions."""
from pathlib import Path
import ast
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
A=C/'evidence/hol-remaining100-completed-audit-source-v2'
O=C/'evidence/hol-remaining100-completed-audit-independent-v2'
t=(A/'test-guard-v2-final.py').read_text()
prefix=t[:t.index("case('complete fictional recovered chain')")]
prefix=prefix.replace("OUT=C/'evidence/hol-remaining100-completed-audit-source-v2/pure-tests-final'", "OUT=C/'evidence/hol-remaining100-completed-audit-independent-v2/independent-semantics'")
later=ast.get_source_segment(t,next(n for n in ast.parse(t).body if isinstance(n,ast.FunctionDef) and n.name=='later'))
cases=r'''
case('independent complete fictional chain')
case('independent complete later terminal chain',lambda s,a,p:later(s,a,p))
for k in ['one_shot','serial_slot_assigned','all_jobs_since_recovery_listed']:
    case('activation refuses false '+k,lambda s,a,p,k=k:a.__setitem__(k,False),False)
for label in ['certificate','peer','metadata','missing','outcome']:
    for field in ['proof_acceptance','full_port_complete']:
        case(label+' refuses broadened '+field,lambda s,a,p,l=label,k=field:s.objects[p[l]].__setitem__(k,True),False)
case('known producer launcher omitted',lambda s,a,p:s.objects[p['certificate']]['all_known_launcher_pids'].remove(230419),False)
for pid in [222775,225409,226892]:
    case('historical launcher omitted '+str(pid),lambda s,a,p,pid=pid:s.objects[p['certificate']]['all_known_launcher_pids'].remove(pid),False)
for label in ['absence','final_absence']:
    for index in [0,123,124,229]:
        def remove(s,a,p,l=label,i=index):
            d=s.objects[p[l]];old=d['leaders'].pop(i);d['groups'].remove(old['pgrp'])
        case(label+' refuses incomplete union at '+str(index),remove,False)
def later_change(s,a,p,key,value):
    later(s,a,p);s.objects[p['certificate']]['later_jobs'][0][key]=value
for key,value in [('session_id',42729),('receipt_refs',[]),('all_command_receipts_listed',False),('unrecorded_child_group_identity',True)]:
    case('later refuses '+key,lambda s,a,p,k=key,v=value:later_change(s,a,p,k,v),False)
def no_later_launcher(s,a,p):
    later(s,a,p);s.objects[p['certificate']]['all_known_launcher_pids'].remove(123457)
case('later launcher omitted',no_later_launcher,False)
def no_later_group(s,a,p):
    later(s,a,p)
    for l in ['absence','final_absence']:
        s.objects[p[l]]['leaders'].pop();s.objects[p[l]]['groups'].remove(123456)
case('later receipt group omitted from both scans',no_later_group,False)
def later_bad_time(s,a,p):
    later(s,a,p);s.objects['/fictional/later/outcome.json']['started_utc']=tm(1,59)
    s.objects['/fictional/later/collection.json']['tool_result']['output']=json.dumps(s.objects['/fictional/later/outcome.json'])
case('later job overlaps retained producer interval',later_bad_time,False)
def later_fake_terminal(s,a,p):
    later(s,a,p);s.objects['/fictional/later/collection.json']['tool']='persisted_outcome'
case('persisted later outcome substituted for tool collection',later_fake_terminal,False)
def live(s,a,p,field,value):
    d=s.objects[p['final_absence']]['observations'][0]
    d[field]=value
    parts=d['raw_stat'].split(') ',1);fields=parts[1].split()
    if field=='pid':parts[0]=str(value)+' (fictional'
    else:fields[2]=str(value)
    d['raw_stat']=parts[0]+') '+' '.join(fields)+'\n'
case('raw-consistent known launcher live',lambda s,a,p:live(s,a,p,'pid',230419),False)
case('raw-consistent first baseline group live',lambda s,a,p:live(s,a,p,'pgrp',1),False)
case('raw-consistent last producer group live',lambda s,a,p:live(s,a,p,'pgrp',1105),False)
case('duplicate raw absence PID',lambda s,a,p:s.objects[p['final_absence']]['observations'].append(copy.deepcopy(s.objects[p['final_absence']]['observations'][0])),False)
'''
tail=t[t.index('BLOCK=False\nOUT.mkdir'):]
(O/'test-independent-semantics.py').open('x').write(prefix+later+'\n'+cases+'\n'+tail)
print('Prepared independent fictional recovery and scheduling cases')
