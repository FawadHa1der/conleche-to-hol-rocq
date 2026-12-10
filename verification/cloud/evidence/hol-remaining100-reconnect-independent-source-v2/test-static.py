"""Source-only schema/delta checks; never executes certificate assembly or guards."""
import ast
import hashlib
import json
from pathlib import Path

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
P = C / 'evidence/hol-remaining100-reconnect-source-v2'
source = (P / 'assemble-certificate.py').read_bytes()
tree = ast.parse(source)
guard = ast.parse((C / 'evidence/guard-hol-remaining100-completed-audit-v3.py').read_bytes())
functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
guard_functions = {n.name: n for n in guard.body if isinstance(n, ast.FunctionDef)}
assignments = {n.targets[0].id:n.value for n in tree.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
checks = []
def check(name, value):
    checks.append({'name':name,'passed':bool(value)})
    assert value, name
def declared_fields(name):
    return set(ast.literal_eval(assignments[name].args[0].func.value).split())
def guarded_fields(name, argument):
    node = next(n for n in ast.walk(guard_functions[name]) if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name) and n.func.id == 'exact'
                and isinstance(n.args[0], ast.Name) and n.args[0].id == argument)
    return set(ast.literal_eval(node.args[1]).split())
certificate_fields = declared_fields('FIELDS')
job_fields = declared_fields('JOB_FIELDS')
check('exact26 certificate keys equal V3 guard', len(certificate_fields) == 26
      and certificate_fields == guarded_fields('validate_recovery', 'certificate'))
check('exact7 later-job keys equal V3 guard', len(job_fields) == 7
      and job_fields == guarded_fields('verify_later_jobs', 'job'))
peer_fields = guarded_fields('validate_peer', 'value')
check('peer schema remains exact15 fields', len(peer_fields) == 15)
check('old certificate pin unchanged', ast.literal_eval(assignments['OLD_CERT_SHA']) ==
      'd35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea')
known = assignments['KNOWN']
check('all three known actual sessions pinned', [ast.literal_eval(key) for key in known.keys] == [82422,52489,11972])
for key, node in zip(known.keys, known.values):
    check('known anchor fields ' + str(ast.literal_eval(key)), {ast.literal_eval(k) for k in node.keys}
          == ({'receipt_refs'} if ast.literal_eval(key) == 11972 else {'collection','outcome','launch_start','receipt_refs'}))
known_text = ast.unparse(known)
check('full known receipt hashes', all(h in known_text for h in (
    'bb57155e92d574ea272015e2c90c6578989f5ab3f095dff1a4854f1a50e87f97',
    'de0923d5feefd8215b14a099ac351b46538acba8ef63f82857f2e16ffde5e079',
    '5a704b30d19696188f5316b40059933541568ba370fb1323ca7bdc2594b48c59')))
assemble = functions['assemble']; body = ast.unparse(assemble)
check('complete finite list not fixed two', 'len(later_jobs) >= 3' in body and 'len(later_jobs) == 2' not in body)
check('ordered known lower bounds', 'sessions[:3] == [82422, 52489, 11972]' in body)
check('all later sessions unique and exclude original', 'len(sessions) == len(set(sessions))' in body and '42729 not in sessions' in body)
check('actual11972 verify/split session required', 'verified_split_session_id == 11972' in body and 'verified_split_session_id in sessions[2:]' in body)
check('complete nonempty receipt lists', "type(job['receipt_refs']) is list and bool(job['receipt_refs'])" in body)
check('known anchors cannot be replaced', "require(job[key] == value, 'known actual later-job anchor changed')" in body)
check('fresh peer and absence references', "new_peer_ref != old['independent_recovery_review']" in body
      and "fresh_absence_ref != old['fresh_absence']" in body)
update = next(n for n in ast.walk(assemble) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
              and isinstance(n.func.value, ast.Name) and n.func.value.id == 'result' and n.func.attr == 'update')
check('only five certificate fields change', {kw.arg for kw in update.keywords} ==
      {'recorded_utc','independent_recovery_review','fresh_absence','later_jobs','all_known_launcher_pids'})
check('unchanged original copied deeply', 'result = copy.deepcopy(old)' in body)
check('original transport remains lost and proof flags false', all("result['"+name+"'] is False" in body for name in
      ('direct_tool_terminal_collected','parent_exit_reobserved','proof_acceptance','full_port_complete')))
check('read-only scope remains exact', "result['admission_scope'] == 'independent_read_only_completed_auditor_only'" in body)
check('control lower bound includes all three actual jobs', ast.literal_eval(assignments['KNOWN_CONTROLS']) == {12574,12577,19626,19629,21612,21615})
check('no runtime imports', all(not isinstance(n, ast.Import) or all(a.name in {'copy','datetime','hashlib','json','re'} for a in n.names) for n in tree.body))
calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
check('no I/O/execution entry points', not any(isinstance(n.func, ast.Name) and n.func.id in
      {'open','exec','eval','compile','input','print'} for n in calls))
check('no process or filesystem calls', not any(isinstance(n.func, ast.Attribute) and n.func.attr in
      {'read_bytes','read_text','write_bytes','write_text','Popen','run','system','mkdir','stat','lstat','iterdir'} for n in calls))
check('no main entry', not any(isinstance(n, ast.If) for n in tree.body))
template = json.loads((P / 'certificate-template.json').read_text())
peer_template = json.loads((P / 'peer-template.json').read_text())
check('inert certificate template exact26', set(template) == certificate_fields and template['recorded_utc'] is None
      and template['receipt_refs'] is None and template['later_jobs'] is None)
check('inert peer template exact15', set(peer_template) == peer_fields and peer_template['recorded_utc'] is None
      and peer_template['source_review_passed'] is None and peer_template['checked_files'] is None)
result = {'schema':'hol_remaining100_reconnect_source_static_checks_v2',
          'source_sha256':hashlib.sha256(source).hexdigest(),'checks':checks,'passed':len(checks),
          'assembler_or_guard_function_executed':False,'actual_metadata_or_archive_or_process_reads':False,
          'proof_acceptance':False,'full_port_complete':False}
with (C / 'evidence/hol-remaining100-reconnect-independent-source-v2/reproduced-static-result.json').open('x') as stream:
    json.dump(result,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({key:result[key] for key in ('passed','source_sha256')}))
