"""Read-only exact single-parenthesis source repair and source-compile proposal.
No compiler, parser/theorem initializer, FIFO, signal or parent mutation.
"""
from pathlib import Path
import argparse,ast,difflib,hashlib,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');opts=ap.parse_args();out=Path(opts.output);assert not out.exists()
P=L/'hol-native-promise-protocol-build-proposal-v4.json';assert sha(P)=='22a02e254ace124de52c0b51c85f4a707e82504f43227991a12c1682ed6f907d';p=load(P)
B=L/'hol-native-promise-protocol-build-proposal-v3.json';assert sha(B)=='63d478f27b50909e40eb057933e13e594461671c3f92bfd88ca0a0b2d5c99eeb';base=load(B)
Q=Path(p['source_plan']);assert sha(Q)==p['source_plan_sha256']=='72c58f323ad3c60399a2de4280f39b0d2179fbf074eacee7365141d908645759';q=load(Q)
old=Path(q['original_source']);new=Path(q['new_source']);assert sha(old)==q['original_source_sha256']=='2232ab7abbe93f188dcca2248085f556aa17a3bfcf7c2e2fc9f5038b96825a32';assert sha(new)==q['new_source_sha256']=='19c8290c9f45fd90961132985129b642f94ed18c1b16d74274bf9d73f59238c7'
a=old.read_text();z=new.read_text();assert a==q['original_source_text']and z==q['new_source_text']
assert q['exact_old_fragment']=='(num->source_promise_payload option option)'and q['exact_new_fragment']=='(num->(source_promise_payload option) option)'
assert a.count(q['exact_old_fragment'])==1 and a.replace(q['exact_old_fragment'],q['exact_new_fragment'])==z
assert q['unified_diff']==''.join(difflib.unified_diff(a.splitlines(True),z.splitlines(True),fromfile=str(old),tofile=str(new)))
marker='let SOURCE_PROMISE_REPLACE_AT = prove';assert a[a.index(marker):]==z[z.index(marker):]
statements=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',z)
assert len(statements)==21 and statements==re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',a)
assert [dict(name=n,statement=t,sha256=hashlib.sha256(t.encode()).hexdigest())for n,t in statements]==q['theorem_statements']
assert re.findall(r'^open (\w+);;',z,re.M)==['Con_leche','Source_table_records']and not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',z)
parser=Path(q['parser_source']);assert sha(parser)==q['parser_source_sha256']==base['pinned_files'][str(parser)]
for e in q['parser_excerpts']:assert '\n'.join(parser.read_text().splitlines()[e['first_line']-1:e['last_line']])==e['text']
assert 'and apptype i = (atomictypes ++ (type_constructor >> (fun x -> [x])'in q['parser_excerpts'][0]['text']
assert '||| nothing) >> mk_apptype) i'in q['parser_excerpts'][0]['text']
assert 'else failwith "parse_inductive_type_specification: junk after def"'in q['parser_excerpts'][1]['text']
for pk,hk in [('failed_proof_receipt','failed_proof_receipt_sha256'),('failed_proof_archive','failed_proof_archive_sha256'),('failed_boundary_verifier','failed_boundary_verifier_sha256'),('failed_boundary_review','failed_boundary_review_sha256'),('prior_numconv_repair_plan','prior_numconv_repair_plan_sha256')]:assert sha(q[pk])==q[hk]
failed=load(q['failed_proof_receipt']);assert not failed['new_parent_retained']and failed['remaining_authenticated_new_processes']==[]and failed['guard_stop']is None
assert p['current_boundary_verifier']==q['failed_boundary_verifier']and p['current_boundary_verifier_sha256']==q['failed_boundary_verifier_sha256']
assert p['parent_identity']==base['parent_identity']==q['selected_parent_identity']and p['parent_identity']['pid']==3731
assert p['native_live_retained']==13 and p['linux_terminal_historical']==48 and p['old61_metadata_historical_only']
assert 'all60_parents_retained'not in p and 'all61_parents_retained'not in p
for k in ['compile_environment','limits','preprocessor','ocamlobjinfo','object_reader','expected_interface_crcs','forbidden_required_initialized_globals']:assert p[k]==base[k],k
assert p['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert len(p['new_sources'])==1;n=p['new_sources'][0];bn=base['new_sources'][0]
for k in ['unit','compiled_name','available_globals','source_open_dependencies','uses_reviewed_original_camlp5','fresh_inferred_interface']:assert n[k]==bn[k]
assert n['source']==str(new)and n['source_sha256']==sha(new)and n['unit']=='Source_actual_promise_protocol'
assert n['command']==[s.replace(base['build_directory'],p['build_directory'])for s in bn['command']]
builder=Path(p['builder']);assert sha(builder)==p['builder_sha256']=='875b1a275529977b536b158561e7f75c19409ce1f1849eb97446bed240512c1a'
original=Path(base['builder']).read_text();assert sha(base['builder'])==base['builder_sha256']=='3675853a1dbe61d07aff9e888d1d6f2564a88acc85af2c1313c6bc9696d71bc3'
expected=original.replace('hol-native-promise-protocol-build-proposal-v3.json',P.name).replace('import argparse,datetime,hashlib,json,os,re,shlex,signal,subprocess,time,traceback','import argparse,datetime,hashlib,json,os,re,shlex,signal,subprocess,tempfile,time,traceback')
addition="""# Exact reviewed failed-request suffix and13-native/48-terminal preservation, before admission.
boundary_dir=Path(tempfile.mkdtemp(prefix='conleche-promise-typeapp-compile-boundary-'))
boundary_report=boundary_dir/'readback.json';boundary_log=boundary_dir/'stdoutstderr.log'
boundary_run=subprocess.run([d['python'],d['current_boundary_verifier'],'--output',str(boundary_report)],capture_output=True,text=True,timeout=60)
boundary_log.write_text(boundary_run.stdout+boundary_run.stderr)
assert boundary_run.returncode==0,(boundary_run.returncode,str(boundary_log))
boundary=json.loads(boundary_report.read_text());assert boundary['native_count']==13 and boundary['linux_terminal_count']==48 and boundary['old_parent_identity']==d['parent_identity']
"""
expected=expected.replace('initial=preflight()',addition+'initial=preflight()').replace("linux_parents_untouched=True,commands=[],new_source_outputs=[])","native_live_retained=13,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False,\n    failed_boundary_readback=str(boundary_report),failed_boundary_readback_sha256=sha(boundary_report),commands=[],new_source_outputs=[])")
assert builder.read_text()==expected;ast.parse(expected)
assert sha(p['builder_diff'])==p['builder_diff_sha256']and Path(p['builder_diff']).read_text()==''.join(difflib.unified_diff(original.splitlines(True),expected.splitlines(True),fromfile=base['builder'],tofile=str(builder)))
for f,h in base['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
assert not Path(p['build_directory']).exists()
# Preserve actual first-found ABI selection; no compiler process is used here.
cmd=n['command'];dirs=[Path(cmd[i+1])for i,s in enumerate(cmd)if s=='-I'];pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);selected=[];comparisons=0
for unit in ['Hol_fast','Con_leche','Source_table_records']:
 candidates=[d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists()];assert candidates
 f=candidates[0];assert str(f)in p['pinned_files']and sha(f)==p['pinned_files'][str(f)]
 text=subprocess.check_output([p['ocamlobjinfo'],str(f)],text=True,timeout=15);imports={name:h for h,name in pat.findall(text)}
 for name,h in imports.items():assert p['expected_interface_crcs'][name]==h,(unit,name);comparisons+=1
 assert imports[unit]==p['expected_interface_crcs'][unit]
 selected.append(dict(unit=unit,path=str(f),sha256=sha(f),self_crc=imports[unit],imports=imports))
numplan=load(q['prior_numconv_repair_plan'])
for provider in numplan['direct_initialized_providers']:
 for pk,hk in [('accepted_proposal','proposal_sha256'),('accepted_receipt','receipt_sha256'),('root_review','root_review_sha256')]:assert sha(provider[pk])==provider[hk]
 for f,h in provider['triples'].items():assert sha(f)==h
assert 'checker5-warm-attempt3'in next(x for x in numplan['direct_initialized_providers']if x['unit']=='Con_leche')['accepted_receipt']
live=None
if opts.live_readback:
 import tempfile
 D=Path(tempfile.mkdtemp(prefix='conleche-typeapp-prebuild-live-'));report=D/'readback.json'
 r=subprocess.run([p['python'],p['current_boundary_verifier'],'--output',str(report)],capture_output=True,text=True,timeout=60);(D/'stdoutstderr.log').write_text(r.stdout+r.stderr);assert r.returncode==0,(r.returncode,r.stdout,r.stderr)
 live=load(report);assert live['native_count']==13 and live['linux_terminal_count']==48 and live['old_parent_identity']==p['parent_identity']and live['old_parent_ready']
result=dict(status='promise_typeapp_repair_source_prebuild_review_passed_no_compile',proposal_sha256=sha(P),repair_plan_sha256=sha(Q),reviewer_sha256=sha(__file__),all21_theorem_statement_and_proof_bytes_identical=True,only_datatype_inner_option_parentheses_changed=True,exact_local_parser_source_diagnosis=True,
 pins=len(p['pinned_files']),selected_interfaces=selected,selected_interface_crc_comparisons=comparisons,compile_guards=p['limits'],compiler_preprocessor_include_global_maps_unchanged=True,monitor_and_finally_reap_unchanged=True,
 native_live_count=13,linux_terminal_count=48,current_failure_boundary=live,live_readback_skipped=not opts.live_readback,all_original_sources_and_attempts_preserved=True,no_compiler_parser_initializer_proof_fifo_or_parent_action=True,
 next_gate='Separate root code/resource review and explicit source-compile slot required. This only proposes a syntax correction; no HOL parser or theorem initializer success is claimed.')
assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],report=str(out),sha256=sha(out)),indent=2))
