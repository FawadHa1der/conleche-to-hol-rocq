"""Source-only metadata validation and fictional mutations; never issue root history."""
import copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;source=H/'assemble.py';ns={'__name__':'source_test_only','__file__':str(source)}
exec(compile(source.read_bytes(),str(source),'exec'),ns)
cache={};checks=[]
def reader(p,h):
 value=ns['read'](p,h);cache[(str(p),h)]=copy.deepcopy(value);return value
base,jobs,controls,disposition=ns['validate'](reader)
assert len(jobs)==7 and len(controls)==42 and jobs[:5]==base['jobs'];checks.append('actual finite metadata builds exact5plus2 job vector without issuing authority')
assert jobs[3]['session_id']is None and jobs[-2]['receipt_refs'][-1]['sha256']=='65d940393f00dbb895a6f6076244c504dde2bb930718155444ba872529e852ad';checks.append('genuine null session and raw stopped-receipt descriptor preserved')
def mutation(label,path,change):
 altered=copy.deepcopy(cache);keys=[k for k in altered if k[0]==str(path)];assert len(keys)==1,label;change(altered[keys[0]])
 def fake(p,h):return copy.deepcopy(altered[(str(p),h)])
 try:ns['validate'](fake)
 except (ValueError,KeyError,IndexError,TypeError):checks.append(label);return
 raise AssertionError('mutation accepted: '+label)
mutation('reject missing old job',ns['BASE'],lambda d:d['jobs'].pop())
mutation('reject rewritten genuine null session',ns['BASE'],lambda d:d['jobs'][3].update(session_id=999))
mutation('reject prior control omission',ns['BASE'],lambda d:d['all_known_control_pids'].pop())
mutation('reject missing failed receipt',ns['PRE'],lambda d:d['command_receipts'].pop())
mutation('reject omitted producer parent',ns['PRE'],lambda d:d['new_controls'].remove(105205))
mutation('reject reordered failed leaders',ns['PRE'],lambda d:d['new_leaders'].reverse())
mutation('reject missing final control',ns['DELTA'],lambda d:d['required_absent_pids'].pop())
mutation('reject invented poll timestamps claim',ns['DELTA'],lambda d:d.update(per_poll_local_timestamps_available=True))
mutation('reject other preserved failed session',ns['DISPOSITION'],lambda d:d.update(failed_session=35992))
mutation('reject boolean failure identity',ns['DISPOSITION'],lambda d:d.update(failed_session=True))
mutation('reject wrong preservation session',ns['DISPOSITION'],lambda d:d.update(preserved_by_sessions=[46479]))
mutation('reject failed origin acceptance',ns['DISPOSITION'],lambda d:d.update(usable_as_origin=True))
mutation('reject independent blocking finding',ns['PEER'],lambda d:d.update(blocking_findings=['blocked']))
mutation('reject root masquerading as peer',ns['PEER'],lambda d:d.update(reviewer='root'))
mutation('reject old generation4 route fallback',ns['FRAGMENT'],lambda d:d.update(collection_schema='promotion_generation4_preservation_actual_tool_terminal_collection_v1'))
mutation('reject archive missing parent control',ns['FRAGMENT'],lambda d:d['control_pids'].remove(109916))
mutation('reject archive wrong role',ns['FRAGMENT'],lambda d:d.update(role='ordinary_proof_or_audit'))
last=jobs[-2]['receipt_refs'][-1]['path']
mutation('reject rewritten raw negative exit',last,lambda d:d.update(exit_code=1))
mutation('reject changed stop signal',last,lambda d:d['stop_action'][0].update(signal=9))
mutation('reject omitted receipt parent',last,lambda d:d['leader'].update(ppid=1))
record={'schema':'persistent_string_promotion_v11_history_assembly_source_checks_v1','check_count':len(checks),'checks':checks,'checked_metadata_files':ns['checked'],'source':{'path':str(source),'sha256':hashlib.sha256(source.read_bytes()).hexdigest()},'metadata_reader_cache_entries':len(cache),'actual_metadata_validation_performed':True,'fictional_mutation_checks':20,'original_payload_maps_dereferenced':False,'actual_root_history_issued':False,'destination_probed_or_created':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'source-checks.json';p.open('x').write(json.dumps(record,indent=2,sort_keys=True)+'\n');print(json.dumps({'checks':len(checks),'metadata_files':len(cache),'source_check_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'actual_root_history_issued':False,'full_port_complete':False},sort_keys=True))
