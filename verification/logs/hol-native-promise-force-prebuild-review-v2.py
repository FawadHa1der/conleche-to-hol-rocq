"""Read-only force source/compiler/provider review; never builds or loads HOL.
The exact15 retained-parent checker performs metadata-only identity checks.
"""
from pathlib import Path
import argparse,ast,difflib,hashlib,json,re,stat,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 p=Path(p).resolve(strict=True);assert stat.S_ISREG(p.lstat().st_mode)
 return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(e):assert sha(e['path'])==e['sha256'];return Path(e['path'])
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-promise-force-build-proposal-v1.json';assert sha(P)=='91f30974d279e7c0c0582622f59d5b357d1cba85cf3ac488f942cdbe37cde8cc';q=load(P)
base=ref(q['base_proposal']);assert base==L/'hol-native-promise-protocol-build-proposal-v4.json';b=load(base)
assert q['limits']==b['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert q['no_controls_or_proof_authorized']and not q['automatic_retry']and q['protocol_save_required_before_root_compile_grant']
pins=dict(b['pinned_files'])
for p,h in q['additional_pins'].items():
 if p in pins:assert pins[p]==h
 pins[p]=h
for p,h in pins.items():assert sha(p)==h,('changed pin',p)
old=ref(q['builder_template']);new=Path(q['builder']);assert sha(new)==q['builder_sha256'];body=old.read_text()
assert len(q['exact_builder_replacements'])==7
for entry in q['exact_builder_replacements']:assert entry['before']in body;body=body.replace(entry['before'],entry['after'])
assert body==new.read_text();ast.parse(body)
assert ref(q['builder_diff']).read_text()==''.join(difflib.unified_diff(old.read_text().splitlines(True),body.splitlines(True),fromfile=str(old),tofile=str(new)))
# All resource sampling, process creation, timeout handlers and cleanup stay exact.
assert body[body.index('def host():'):body.index('# Exact reviewed')]==old.read_text()[old.read_text().index('def host():'):old.read_text().index('# Exact reviewed')]
tail=old.read_text()[old.read_text().index('initial=preflight()'):]
tail=tail.replace('native_live_retained=14','native_live_retained=15').replace('native_promise_protocol_source_built_not_executed','native_promise_force_source_built_not_executed')
assert body[body.index('initial=preflight()'):]==tail
plan=load(ref(q['source_plan']));original=ref(plan['original_source']).read_text();source=ref(plan['new_source']).read_text();assert q['source']==plan['new_source']
names=plan['stage_labels'];assert len(names)==11 and len(set(names))==11
unlabelled=source
for name in names:
 label='let () = Printf.printf "[SOURCE FORCE STAGE] '+name+'\\n%!";;\n'
 assert unlabelled.count(label)==1;unlabelled=unlabelled.replace(label,'')
repaired=original
assert [c['name']for c in plan['proof_body_changes']]==['SOURCE_FORCE_STEP_GOOD','SOURCE_FORCE_RETURN_TRACE']
for c in plan['proof_body_changes']:
 assert repaired.count(c['original_block'])==1 and c['original_block'].split('`')[1]==c['new_block'].split('`')[1]
 repaired=repaired.replace(c['original_block'],c['new_block'],1)
assert repaired==unlabelled
terms=re.findall(r'^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',source,re.M)
assert terms==re.findall(r'^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',original,re.M)and len(terms)==11
assert [dict(name=n,sha256=hashlib.sha256(t.encode()).hexdigest())for n,t in terms]==plan['all11_statements']
assert re.findall(r'^open (\w+);;',source,re.M)==['Con_leche','Source_actual_promise_protocol']
assert not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',source)
assert ref(plan['source_diff']).read_text()==''.join(difflib.unified_diff(original.splitlines(True),source.splitlines(True),fromfile=plan['original_source']['path'],tofile=plan['new_source']['path']))
root_source=Path('/tmp/hol-native-promise-force-direct-root-source-review-v1.json');assert sha(root_source)=='0790a99212d21d1b273cb1a8979ed87a79498001a55efb17e997d3ae3e5b1368'
cp=load(ref(q['protocol_source_receipt']));provider=cp['new_source_outputs'][0]
assert provider['unit']=='Source_actual_promise_protocol'and provider['self_crc']=='1e87aa8e12ea1bea161efe76a48baab5'
for k in ['source','cmo','cmi']:assert sha(provider[k])==provider[k+'_sha256']
proof=load(ref(q['protocol_proof_receipt']));ep=load(ref(q['protocol_root_endpoint']))
assert ep['checkpoint_sha256']==q['protocol_proof_receipt']['sha256']and ep['baseline_units']==433 and ep['closed_exports']==21 and ep['source_axioms']==3
assert q['selected_parent_identity']==proof['new_parent_identity']and q['selected_parent_identity']['pid']==36025
assert q['selected_baseline_units']==proof['new_baseline_units']and len(q['selected_baseline_units'])==433
assert q['forbidden_required_initialized_globals']==b['forbidden_required_initialized_globals']+['Native_promise_protocol_server']
assert q['available_globals']==sorted(set(q['selected_baseline_units'])-set(q['forbidden_required_initialized_globals']))and len(q['available_globals'])==420
assert {'Hol_fast','Con_leche','Source_table_records','Source_actual_promise_protocol'}<=set(q['available_globals'])
command=[arg.replace(b['build_directory'],q['build_directory']).replace('source_actual_promise_protocol.ml','source_actual_promise_force.ml').replace('source_actual_promise_protocol.cmo','source_actual_promise_force.cmo')for arg in b['new_sources'][0]['command']]
command=command[:1]+['-I',str(Path(provider['cmi']).parent)]+command[1:];assert command==q['command']
expected=dict(b['expected_interface_crcs']);expected[provider['unit']]=provider['self_crc']
dirs=[Path(command[i+1])for i,x in enumerate(command)if x=='-I'];crc=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);selected=[];count=0
for unit in ['Hol_fast','Con_leche','Source_table_records','Source_actual_promise_protocol']:
 path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==pins[str(path)]
 if unit==provider['unit']:assert str(path)==provider['cmi']
 text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in crc.findall(text)}
 for n,h in imports.items():assert expected[n]==h,(unit,n);count+=1
 selected.append(dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit]))
saved='d6a95bfe1becf75fb16034025f6dcf14f25e2c93'
for f,h in [(provider['source'],provider['source_sha256']),(q['protocol_proof_receipt']['path'],q['protocol_proof_receipt']['sha256'])]:
 rel=str(Path(f).relative_to(R/'port'));text=subprocess.check_output(['git','show',saved+':'+rel],cwd=R/'port');assert hashlib.sha256(text).hexdigest()==h
parents=None
if a.live_readback:
 t=Path(tempfile.mkdtemp(prefix='conleche-force-prebuild-'));p=t/'parents.json';reviewer=ref(q['current_boundary']['reviewer'])
 run=subprocess.run([sys.executable,str(reviewer),'--output',str(p)],capture_output=True,text=True,timeout=180);assert run.returncode==0,(run.stdout,run.stderr)
 assert sha(p)==q['current_boundary']['expected_report']['sha256']=='81d09f1a2e682786c1964fc81a14163acf7a9ab55b064b9956d3de88c1ae5411';parents=load(p)
 assert parents['native_count']==15 and any(x['identity']==q['selected_parent_identity']and x['baseline_units']==433 for x in parents['native_parents'])
for f in [q['build_directory'],q['future_receipt'],q['future_stdoutstderr'],q['future_wrapper']]:assert not Path(f).exists(),('already used',f)
result=dict(status='force_one_source_prebuild_read_only_passed_no_execution',proposal_sha256=sha(P),builder_sha256=sha(new),reviewer_sha256=sha(__file__),root_source_review_sha256=sha(root_source),pins=len(pins),selected_provider_crc_checks=count,selected_providers=selected,all11_statements_definitions_and_other9_bodies_unchanged=True,directed_step_and_return_trace_changes=True,diagnostic_stage_labels=11,source_limits=q['limits'],saved_protocol_commit=saved,selected_parent=q['selected_parent_identity'],baseline_units=433,native_count=15,terminal_linux_count=48,current_parent_review=parents,live_readback_skipped=not a.live_readback,no_compiler_proof_fifo_signal_or_parent_action=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
