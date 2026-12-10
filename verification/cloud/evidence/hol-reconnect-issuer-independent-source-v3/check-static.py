"""Static source and fictional list-alias checks only; never runs issuer or dependencies."""
import ast,builtins,hashlib,json,symtable
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
pins={
 str(E/'issue-hol-reconnect-v2.py'):'5766f82c70460489d62a4d838d626b75983dab820f320005c943ae8ab92bbf2b',
 str(E/'issue-hol-reconnect-v3.py'):'c0418ce2e19c3c2afbd90f1c4612f2800fe16dd7db0295025371488f9c1b4cca',
 str(E/'prepare-hol-completed-audit-root-v4.py'):'235348cee54bffb1592450097ebe2b42937d2d5bbd1fc6f51a1358639c7124ef',
 str(E/'observe-hol-reconnect-v3.py'):'3bed35c6e0250d203a1ef437c95dbd8706d501ef24714df91944efbf68c829bd',
 str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 str(E/'hol-remaining100-reconnect-source-v2/assemble-certificate.py'):'0846e82cc78de3813e895181d63eb983ef6431eacb96c212a6e762903791e6f9'}
sources={p:Path(p).read_bytes() for p in pins};checks=[]
def check(name,value):
 if not value:raise AssertionError(name)
 checks.append({'name':name,'passed':True})
for p,h in pins.items():check('source pin '+Path(p).name,hashlib.sha256(sources[p]).hexdigest()==h)
v2=sources[str(E/'issue-hol-reconnect-v2.py')].decode();v3=sources[str(E/'issue-hol-reconnect-v3.py')].decode()
expected=v2.replace("jobs, pids = obs['later_jobs'], obs['all_known_launcher_pids']", "jobs, pids = obs['later_jobs'], list(obs['all_known_launcher_pids'])\n    checked_controls = list(pids)").replace("leaders, pids, same, strict)\n    need(same(leaders", "leaders, checked_controls, same, strict)\n    need(set(checked_controls) == set(pids), 'later control omitted from canonical PID union')\n    need(same(leaders")
check('only approved copied-PID delta',v3==expected)
original=list(range(1,15));old_alias=original
for pid in (1,2,3):old_alias.append(pid)
check('V2 fictional counterexample mutates14 to17',len(original)==17)
original=list(range(1,15));canonical=list(original);accumulator=list(canonical)
for pid in (1,2,3):accumulator.append(pid)
check('V3 fictional canonical list remains14',len(original)==len(canonical)==14 and len(accumulator)==17 and set(accumulator)==set(canonical))
accumulator.append(99)
check('V3 catches omitted later control',set(accumulator)!=set(canonical))
prep=ast.parse(sources[str(E/'prepare-hol-completed-audit-root-v4.py')]);guard=ast.parse(sources[str(E/'guard-hol-remaining100-completed-audit-v3.py')])
load=next(n for n in prep.body if isinstance(n,ast.FunctionDef) and n.name=='load_functions')
names=ast.literal_eval(next(n.value for n in load.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='names' for t in n.targets)))
selected=[n for n in guard.body if isinstance(n,(ast.Assign,ast.AnnAssign)) or isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names]
check('selected guard definitions complete',{n.name for n in selected if isinstance(n,(ast.FunctionDef,ast.ClassDef))}==names)
module=ast.Module(body=selected,type_ignores=[])
text=ast.unparse(module);table=symtable.symtable(text,'<selected-source-static>','exec')
bound={'__name__','__file__','Path','datetime','hashlib','os','re','stat'}|set(names)
for symbol in table.get_symbols():
 if symbol.is_assigned():bound.add(symbol.get_name())
free=set()
def scan(block):
 for symbol in block.get_symbols():
  if symbol.is_referenced() and symbol.is_global():free.add(symbol.get_name())
 for child in block.get_children():scan(child)
scan(table)
check('selected guard global closure',not (free-bound-set(dir(builtins))))
check('selected reader globals are supplied',all(x in v3 for x in ("'Path': Path", "'hashlib': hashlib", "'os': os", "'stat': stat")))
check('preparer review schema V4',"review['schema'] == 'hol_completed_audit_root_preparer_root_source_review_v4'" in v3)
check('new peer metadata anchor remains original',"guard['validate_peer'](peer, old['root_metadata_observation'], snapshot, same)" in v3)
check('all derivation pins required in peer',"all(peer['checked_files'].get(p) == h for p, h in obs['input_pins'].items())" in v3)
markers=["context = guard['validate_recovery'](snapshot, old",'snapshot.finish()',"absence = guard['scan_groups'](leaders)","certificate = assembler['assemble']", "new_context = guard['validate_recovery']",'snapshot.finish()', 'certificate_ref = write(CERT, certificate)']
position=0
for marker in markers:
 position=v3.index(marker,position)+len(marker)
check('old guard rehash scan assemble new guard rehash write order',True)
check('real scan refusal preserved',"except guard['GroupScanRefusal'] as error:" in v3 and "write(ISSUE / 'failed-absence.json', error.report)" in v3)
check('original transport flags remain false',"'direct_tool_terminal_collected': False, 'parent_exit_reobserved': False" in v3)
check('exclusive certificate write',"with path.open('xb')" in v3 and "not os.path.lexists(CERT)" in v3)
for forbidden in ('Popen','subprocess','os.system','execv','git '):check('no issuer launch '+forbidden,forbidden not in v3)
print(json.dumps({'schema':'hol_reconnect_issuer_static_checks_v3','status':'passed','case_count':len(checks),'checks':checks,
 'checked_files':pins,'actual_issuer_executed':False,'actual_inputs_read':False,'process_scan_performed':False,
 'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
