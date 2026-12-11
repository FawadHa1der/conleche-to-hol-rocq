"""Supporting AST/byte review only: no target import, generator execution, issuer or confirmer."""
import ast,datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-launch-independent-v6/helper-conservation'
O=E/'persistent-string-promotion-final-absence-root-launch-v6';OLD=E/'persistent-string-promotion-final-absence-root-launch-v5'
S=E/'persistent-string-promotion-final-absence-source-setup-v6';COL=E/'persistent-string-promotion-final-absence-source-v5'
checked={};buffers={};checks=[]
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h):
 p=Path(p);need(p.is_relative_to(C),'source/control domain')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=16*2**20,'bounded canonical source/control')
 b=p.read_bytes();t=p.lstat();need(len(b)==s.st_size and all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'source/control identity stable')
 need(sha(b)==h,'exact pinned source/control digest')
 if str(p)in checked:need(checked[str(p)]==h,'stable repeat pin')
 checked[str(p)]=h;buffers[str(p)]=b;return b
def doc(p,h):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
manifest=doc(O/'source-manifest.json','87e8098847ba23e0d394e314fd09ebc34b57cb1aec4abf14d10db930de66509b')
freeze=doc(O/'source-freeze.json','6f7d53a0bcb2d73bb3aa0346820fe0c38bd47f106b0aaa01eb94f8cebfc52216')
need(manifest['file_count']==len(manifest['files'])==21,'manifest21 declared source/context controls')
need(freeze['manifest']==ref(O/'source-manifest.json'),'source freeze binds manifest')
# Read source and source-control records only. Parent independently joins the
# three actual acceptance/applicability/source-review envelopes.
excluded={str(C/n)for n in ('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json','persistent-string-promotion-final-absence-root-source-review-v5.json')}
need(set(manifest['files'])-set(p for p in manifest['files']if p.startswith(str(E)+'/'))==excluded,'exact three external metadata joins deferred to parent')
for p,h in manifest['files'].items():
 if p not in excluded:read(p,h)
need(checked[str(S/'build-launch-source.py')]=='e15cd7c920d6a130d90b203227e2c968fd317aa93d178dc73b7cd0a22955c31f','exact generator full pin')
params=json.loads(buffers[str(S/'parameters.resolved.json')]);generation=json.loads(buffers[str(O/'source-generation.json')])
need(params=={'actual_capture_acceptance_sha256':'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a','prepared_result_sha256':'2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d','root_source_review_sha256':'f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206'},'exact three concrete source parameter values')
need(generation['parameters']==ref(S/'parameters.resolved.json'),'generation parameter source pin')
common={
 'persistent-string-promotion-final-absence-source-v4':'persistent-string-promotion-final-absence-source-v5',
 'persistent-string-promotion-final-absence-root-launch-v5':'persistent-string-promotion-final-absence-root-launch-v6',
 'persistent-string-promotion-final-absence-v5':'persistent-string-promotion-final-absence-v6',
 'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json':'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json',
 '735fec1aaa29ec4b9671650577a9151a67652931c3706b7f127239c1966fd8bb':'f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e',
 '3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1':params['actual_capture_acceptance_sha256'],
 'c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6':params['prepared_result_sha256']}
changes={'issue-request.py':{**common,
 'persistent-string-promotion-boundary-bindings-v5':'persistent-string-promotion-boundary-bindings-v6',
 'persistent-string-promotion-final-absence-root-disposition-v5.json':'persistent-string-promotion-final-absence-root-disposition-v6.json',
 'persistent-string-promotion-final-absence-root-source-review-v4.json':'persistent-string-promotion-final-absence-root-source-review-v5.json',
 'c0b1c98bf57ef54db510aebe8a9ce8c2df2be63ed797a9c65ef92883cb8e88f8':'a8fc8fb175832e55ee1f2254ab0bf192c121d083156790e1297c5dde2928df3c',
 'a2cf62fd5dadaf73c48ac9b6a4c4cb46ad64558281b1760bfec17669304ae221':params['root_source_review_sha256'],
 '[35992,46479,72360,87689]':'[35992,46479,64642,72360,73700,87689]'},
 'confirm-scan.py':{**common,
 'cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20':'ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4',
 'persistent-string-promotion-final-absence-root-actual-terminal-review-v2.json':'persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json'}}
# Decode only generator dictionary literals/parameter references; never execute it.
gentree=ast.parse(buffers[str(S/'build-launch-source.py')]);sub=next(n for n in gentree.body if isinstance(n,ast.FunctionDef)and n.name=='substitutions')
def literal(n):
 if isinstance(n,ast.Constant):return n.value
 if isinstance(n,ast.Dict):return {literal(k):literal(v)for k,v in zip(n.keys,n.values)}
 if isinstance(n,ast.Subscript)and isinstance(n.value,ast.Name)and n.value.id=='parameters':return params[ast.literal_eval(n.slice)]
 raise ValueError('nonliteral generator map expression')
gcommon=literal(next(n.value for n in sub.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='common'))
branch=next(n for n in sub.body if isinstance(n,ast.If))
need(ast.dump(branch.test,include_attributes=False)==ast.dump(ast.parse("name == 'issue-request.py'",mode='eval').body,include_attributes=False),'exact generator branch condition')
def update(nodes):
 calls=[n.value for n in nodes if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)]
 need(len(calls)==1 and ast.unparse(calls[0].func)=='common.update','single generator map extension')
 return literal(calls[0].args[0])
need({**gcommon,**update(branch.body)}==changes['issue-request.py'],'independent issuer map equals generator AST literals')
need({**gcommon,**update(branch.orelse)}==changes['confirm-scan.py'],'independent confirmer map equals generator AST literals')
conservation={};helper_count=0
for name,substitutions in changes.items():
 before=buffers[str(OLD/name)];after=buffers[str(O/name)];text=before.decode();counts={}
 for old,new in substitutions.items():
  need(old!=new and new not in text and text.count(old)>0,'distinct occurring substitution '+name+':'+old)
  counts[old]=text.count(old);text=text.replace(old,new)
 need(text.encode()==after,'exact independently reconstructed V6 bytes '+name)
 reverse=after.decode()
 for old,new in reversed(list(substitutions.items())):
  need(reverse.count(new)==counts[old],'exact inverse occurrence count '+name)
  reverse=reverse.replace(new,old)
 need(reverse.encode()==before,'inverse exactly recovers full predecessor bytes '+name)
 bt,at=ast.parse(before),ast.parse(after)
 need(ast.dump(ast.parse(reverse),include_attributes=False)==ast.dump(bt,include_attributes=False),'inverse full AST equality '+name)
 bdefs=[n for n in bt.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];adefs=[n for n in at.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
 wanted=['read','save']if name=='issue-request.py'else['read','doc','ref','canon']
 need([n.name for n in bdefs]==[n.name for n in adefs]==wanted,'exact helper names '+name)
 helperrows={}
 for b,a in zip(bdefs,adefs):
  br=ast.get_source_segment(before.decode(),b).encode();ar=ast.get_source_segment(after.decode(),a).encode()
  need(br==ar,'byte identical helper '+name+':'+b.name);need(ast.dump(b,include_attributes=False)==ast.dump(a,include_attributes=False),'AST identical helper '+name+':'+b.name)
  helperrows[b.name]={'definition_sha256':sha(br),'bytes':len(br),'byte_identical':True,'ast_identical':True};helper_count+=1
 # Calls preserve function targets and argument structure modulo only allowed
 # literal substitutions; inverse source equality already establishes semantics.
 bcalls=[ast.dump(n.func,include_attributes=False)for n in ast.walk(bt)if isinstance(n,ast.Call)]
 acalls=[ast.dump(n.func,include_attributes=False)for n in ast.walk(at)if isinstance(n,ast.Call)]
 normalized_calls=[]
 for target in acalls:
  for old,new in reversed(list(substitutions.items())):target=target.replace(new,old)
  normalized_calls.append(target)
 need(bcalls==normalized_calls,'every operational call target and occurrence conserved after exact routing substitutions '+name)
 need(len(bt.body)==len(at.body),'top-level statement count unchanged '+name)
 g=generation['conservation'][name]
 need(g['substitution_occurrences']==counts and g['unchanged_definitions']==sorted(wanted)and g['inverse_substitution_byte_identical']is True,'generation conservation claims independently checked '+name)
 need(generation['sources'][name]==ref(O/name),'generation source descriptor '+name)
 conservation[name]={'before':ref(OLD/name),'after':ref(O/name),'substitution_count':len(substitutions),'substitution_occurrences':counts,'substitutions':substitutions,'helper_definitions':helperrows,'operational_call_count':len(acalls),'call_targets_and_occurrences_unchanged_after_exact_routing_substitutions':True,'full_inverse_bytes_equal':True,'full_inverse_ast_equal':True}
need(helper_count==6,'all six helper definitions byte/AST unchanged')
confirm=buffers[str(O/'confirm-scan.py')].decode();oldconfirm=buffers[str(OLD/'confirm-scan.py')].decode()
# Exact invariant predicate/route statements are present in both sources.
anchors={
 'synchronous_null_session_no_polls':"assert collection['session_id']is None and collection['collections']==[]",
 'full11_validator_invocation':"adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1';ns['validate_collection'](adapted,argv,outcome)",
 'raw_stat_reparse':"for row in raw['observations']:assert canon(h['parse_fresh_proc_stat'](str(row['pid']),row['raw_stat']))==canon(row)",
 'raw_report_shape':"assert set(raw)==set('started_utc finished_utc groups observations members errors disappeared'.split())",
 'raw_outcome_equality':"assert canon(outcome['raw_scan'])==canon(raw)",
 'absence_projection_equality':"assert canon(absence)==canon(expected)",
 'absence_validator':"recovery['validate_absence'](absence,prepared['leaders'],prepared['required_absent_pids'],recovery['utc'](prepared['latest_history_utc']),recovery['utc'](outcome['finished_utc']),legacy,col['ABSENCE_SCHEMA'])",
 'chronology':"assert all(ns['utc'](a)<=ns['utc'](b)for a,b in zip(times,times[1:]))",
 'outcome_false_flags':"assert all(outcome[k]is False for k in ('actual_preparation_revalidated','command_child_spawned','compiler_launch_authorized','proof_acceptance','full_port_complete'))",
 'actual_start_command_join':"assert canon(collection['start'])==canon(doc(O/'start.json')) and canon(collection['start']['arguments'])==canon(doc(O/'command-request.json')['arguments'])",
 'activation_validator':"col['validate_activation'](activation,checked[str(H/'collector.py')],read,h['strict_json'],recovery,recovery['utc'](outcome['started_utc']))",
 'prepared_validator':"col['validate_prepared'](prepared,h,recovery,legacy)"}
for label,line in anchors.items():need(confirm.count(line)==oldconfirm.count(line)==1,'retained exact predicate '+label)
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';postraw=read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
posttree=ast.parse(postraw);names='require canon same strict_json integer utc no_acceptance validate_collection'.split()
postdefs={n.name:n for n in posttree.body if isinstance(n,ast.FunctionDef)and n.name in names}
need(len(postdefs)==len(names)==8,'exact eight selected full11 validator functions')
validator=ast.get_source_segment(postraw.decode(),postdefs['validate_collection'])
for label,text in {
 'full11_exact_collection_fields':"schema recorded_utc session_id tool arguments tool_result start collections ",
 'success_primitive_exit':"type(result.get('exit_code')) is int and result['exit_code'] == 0",
 'terminal_has_no_session':"and 'session_id' not in result",
 'stdout_exact_canonical':"output == canon(outcome) + '\\n' and same(strict_json(output), outcome)",
 'last_return_matches_top':"same(collection[key], last[key])",
 'exact_command_argv':"args['cmd'] == shlex.join(argv)",
 'full_poll_chain':"calls = [start, *polls]",
 }.items():need(text in validator,'pinned full11 retained '+label)
need("names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split())"in confirm,'confirmer selects exact same full11 definitions')
need("35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3"in confirm,'confirmer authenticates full11 source')
for name in ('issue-request.py','confirm-scan.py'):
 tree=ast.parse(buffers[str(O/name)])
 calls=[n for n in ast.walk(tree)if isinstance(n,ast.Call)]
 names=[ast.unparse(n.func)for n in calls]
 need(not any(x in ('scan_groups','col[\'main\']','col[\'scan_and_validate\']','h[\'scan_groups\']','subprocess.run','os.system')for x in names),'no direct added scan/dispatch/collector main '+name)
need(freeze['issue_source']==ref(O/'issue-request.py')and freeze['confirm_source']==ref(O/'confirm-scan.py'),'freeze exact reviewed sources')
for value in (manifest,freeze,generation):
 for key in ('execution_authorization','proof_acceptance','full_port_complete'):need(value[key]is False,'source packet nonauthority '+key)
result={'schema':'persistent_string_promotion_final_absence_launch_v6_helper_conservation_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'helper_conservation_review_passed':True,'blocking_findings':[],'scope':'Independent static byte/AST derivation and invariant terminal/raw-scan predicate review only; no target code execution.',
 'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'generator':ref(S/'build-launch-source.py'),'parameters':ref(S/'parameters.resolved.json'),
 'author_manifest':ref(O/'source-manifest.json'),'author_freeze':ref(O/'source-freeze.json'),'helper_definition_count':helper_count,'source_conservation':conservation,
 'retained_predicates':anchors,'full11_validator_source':ref(post),'full11_selected_definition_sha256':{n:sha(ast.get_source_segment(postraw.decode(),postdefs[n]).encode())for n in sorted(postdefs)},
 'external_actual_metadata_joins_deferred_to_parent':{p:manifest['files'][p]for p in sorted(excluded)},
 'operational_notes':['V6 issuer retains the same top-level activation/command-request writes; it is reviewed as executable source but was not executed in this supporting review.','V6 confirmer retains its existing collector source load_sources call and retained terminal validation; all call targets/counts are conserved. No new scan/collector main or command dispatch is added.','Synchronous null session and empty collections are still explicit requirements. An asynchronous actual result would require separate reviewed handling and cannot silently pass this confirmer.','All six helper definitions and complete inverse predecessor bytes/AST are identical. Changes are restricted to13 issuer and9 confirmer path/hash/session-list substitutions.','Prepared-result and actual acceptance descriptors are source parameters here; their actual metadata closure is independently reviewed by the parent.'],
 'target_top_level_imports_executed':False,'generator_executed':False,'issuer_executed':False,'confirmer_executed':False,'collector_executed':False,'actual_scan_performed':False,'proc_access_performed':False,'payload_contents_read':False,'actual_activation_issued':False,'execution_authorization':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
b=enc(result)
with(H/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':{'path':str(H/'review.json'),'sha256':sha(b)},'checked_files':len(checked),'check_count':len(checks),'helper_definition_count':helper_count,'helper_conservation_review_passed':True,'full_port_complete':False},sort_keys=True))
