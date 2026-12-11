"""Independent finite source/metadata review; never calls the materializer."""
import ast, copy, datetime, hashlib, json, re, shlex, stat
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-boundary-builder-source-v6'; O=Path(__file__).parent
I=E/'persistent-string-promotion-recovery-gate-source-v11/integration01-independent-review-v1'
checked={}; checks=[]
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p,h=None):
    p=Path(p); before=p.stat(); b=p.read_bytes(); after=p.stat()
    fields=('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')
    assert stat.S_ISREG(before.st_mode) and not p.is_symlink()
    assert tuple(getattr(before,k)for k in fields)==tuple(getattr(after,k)for k in fields)
    digest=sha(b); assert h is None or digest==h,(str(p),digest,h)
    assert str(p)not in checked or checked[str(p)]==digest
    checked[str(p)]=digest; return b
def doc(p,h=None): return json.loads(read(p,h))
def ref(p): return {'path':str(p),'sha256':checked[str(p)]}
def check(name,value):
    assert value,name
    checks.append(name)
def assignment(tree,name):
    matches=[n for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name]
    assert len(matches)==1,name
    return matches[0]

draft=H/'materialize_boundary.draft.py'; final=H/'materialize_boundary.py'
old=read(draft,'2c476048b5e84120214aa21608492c830ac6825fdab7fee5c2eafd1c473033ac').decode()
new=read(final,'ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd').decode()
ot=ast.parse(old); nt=ast.parse(new); on=assignment(ot,'SOURCES'); nn=assignment(nt,'SOURCES')
os=ast.literal_eval(on.value); ns=ast.literal_eval(nn.value)
root_sha='2715da491368975dfe92512047001e04139edc2a455e5986dc9739f014976494'
peer_sha='46e4fafe4c6dda7b1cef2d9685076e8e7da788787141bb7814884c1dfc682c18'
check('draft has exactly the two historical unresolved review hashes',[k for k,v in os.items()if v[1]is None]==['source_root','source_peer'])
expected=copy.deepcopy(os)
for k,h in [('source_root',root_sha),('source_peer',peer_sha)]: expected[k]=(os[k][0],h)
check('final SOURCES differs only at the two exact review hashes',ns==expected and set(ns)==set(os))
check('all final source descriptors are nonnull well formed hashes',all(isinstance(p,str) and type(h)is str and re.fullmatch('[0-9a-f]{64}',h)for p,h in ns.values()))
oldseg=ast.get_source_segment(old,on);newseg=ast.get_source_segment(new,nn)
check('exact final source reproduced with only the reviewed SOURCES replacement',new==old.replace(oldseg,'SOURCES = '+repr(expected),1))
check('all bytes outside the SOURCES assignment preserved',old.split(oldseg,1)==new.split(newseg,1))
odefs={n.name:ast.get_source_segment(old,n)for n in ot.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef))}
ndefs={n.name:ast.get_source_segment(new,n)for n in nt.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef))}
check('all 31 function and class definition bytes unchanged',len(odefs)==31 and odefs==ndefs)
ot.body.remove(on);nt.body.remove(nn)
check('remaining module AST unchanged',ast.dump(ot)==ast.dump(nt))

root=doc(*ns['source_root']); peer=doc(*ns['source_peer'])
check('exact root and independent source schemas and identities',root['schema']=='persistent_string_promotion_recovery_root_source_review_v11' and root['issuer']=='root' and peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v11' and peer['reviewer']=='gen5_actual_peer_resume')
check('root binds the exact independent review',root['independent_source_review']==ref(ns['source_peer'][0]))
check('both source clearances pass without runtime or proof authority',all(d['source_review_passed']is True and d['blocking_findings']==[] and all(d[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))for d in (root,peer)))
check('historical combined peer clearance remains draft-only',peer['materializer_draft_source_review_passed']is True and peer['materializer_finalized_source_review_passed']is False)
for d in (root,peer):
    assert d['checked_files'][str(draft)]==checked[str(draft)]
    for k in ('plan','guard','outer','helper','source_migration'):
        p,h=ns[k]; assert d['checked_files'][p]==h; read(p,h)
check('both prior maps bind the draft and five unchanged current source descriptors',True)

manifest=doc(H/'manifest.json','02e22af6f867d9fd80b028cabab6070fb27388bf3fb2a899bf43c9aff4054f4c')
for p,v in manifest['checked_files'].items():
    b=read(p,v['sha256']); assert len(b)==v['bytes']
check('all 20 finite author source and metadata pins rehashed',manifest['file_count']==len(manifest['checked_files'])==20)
freeze=doc(H/'freeze.json','3fbc9fe782d657a4a8a1918972ae644f84072e686c210bf2d7e6c089421bc45d')
check('author inert freeze preserved with no retrospective claim upgrade',freeze['manifest']==ref(H/'manifest.json') and freeze['candidate']==ref(draft) and freeze['source_review_passed']is False and freeze['production_finalized_source_created']is False and freeze['null_review_pins']==['source_root','source_peer'])
prior=doc(I/'materializer-template-review.json','a4c1ad34a3b53b991f28aaa5dfade6420f62671a77dbeefc5b3905c34b02c663')
check('prior 21 materializer and interface checks are retained draft evidence',prior['checks_passed']==len(prior['checks'])==21 and prior['inert_draft_review_passed']is True and prior['finalized_materializer_source_review_passed']is False and prior['blocking_findings']==[] and prior['checked_files'][str(draft)]==checked[str(draft)])
check('prior checks cover pure selectors and historical/current reader interfaces',all(s in prior['checks']for s in ['both retained selectors expose new public and old interfaces','complete migration selected in both interface namespaces','base source closure composes only historical Pool inside historical Loop','prepare current verifier has unwrapped snapshot and both provenance arguments']))
for name in ['review-materializer-v2.py','materializer-attempt02-tool-collection.json']:
    p=I/name;read(p,peer['checked_files'][str(p)])
finalizer=H/'finalize-source.py'
read(finalizer,'62e056963b98c003c937714c067b6990a909576596c2164186fe29bd4602639d')
check('finalizer is the exact source approved by both combined clearances',all(d['checked_files'][str(finalizer)]==checked[str(finalizer)]for d in (root,peer)))
record=doc(H/'source-finalization.json','46838aed79b2a7eb37b5ac9a02c0686b774ea2e5d5bdd025c693507fff21d471')
check('finalization record binds exact draft final root and peer',record['schema']=='promotion_boundary_materializer_v6_two_review_pin_finalization_v1' and record['issuer']=='root' and record['draft']==ref(draft) and record['source']==ref(final) and record['source_root_review']==ref(ns['source_root'][0]) and record['source_peer_review']==ref(ns['source_peer'][0]))
check('finalization claims source-only two-pin conservation',record['only_source_root_and_source_peer_sha_literals_changed']is True and record['all_function_bytes_unchanged']is True and all(record[k]is False for k in ('actual_prepare_performed','actual_gate_issued','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))

request=doc(H/'finalize-command-request.json','83eac15d3d74424b70ae8847f25ab337b03f2b33ffa6661a921cf99eb5aeacd5')
argv=request['argv']; py='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
check('closed nine-argument source-finalization command',set(request)=={'cmd','argv','cwd'} and len(argv)==9 and argv[:4]==[py,'-I','-B','-c'] and argv[5:]==[str(finalizer),checked[str(finalizer)],root_sha,peer_sha] and request['cwd']==str(R) and shlex.split(request['cmd'])==argv)
check('retained isolated loader is byte-identical',len(argv[4].encode())==2394 and sha(argv[4].encode())=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
request_read=doc(H/'finalize-command-read-return.json','55d3476c3fae57fb1bffc8a5406191ec59b405aadacd41732d9b9c29d6c0d27a')
check('exact command-read tool return retains the dispatch request',request_read['chunk_id']=='ecf6c9' and request_read['exit_code']==0 and 'session_id'not in request_read and json.loads(request_read['output'])==request)
tool=doc(H/'finalize-tool-return.json','5dd6dd59a21ebb1366fa52483cc70e830750d68fb3adfb7e5a12331804a09f97')
result=tool['tool_result']
check('exact finalizer tool dispatch agrees with the retained command',tool['tool']=='exec_command' and tool['arguments']=={'cmd':request['cmd'],'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':2000})
check('actual finalizer terminal eb3c40 is closed exit zero',result['chunk_id']=='eb3c40' and type(result['exit_code'])is int and result['exit_code']==0 and 'session_id'not in result)
check('finalizer terminal output binds the actual final source and false authority',json.loads(result['output'])=={'finalized_source':ref(final),'actual_prepare_performed':False,'full_port_complete':False})
check('retained local finalization and tool record times are ordered',datetime.datetime.fromisoformat(record['recorded_utc'])<=datetime.datetime.fromisoformat(tool['recorded_utc'].replace('Z','+00:00')))
candidate=C/'persistent-string-promotion-recovery-source-candidate-v11.json'
read(candidate,'36e84a53340f7114301f863fc7c2aef9f059118d4bdf44ea378252b74c7309fc')
read(__file__)
out={'schema':'promotion_boundary_materializer_v6_independent_final_source_checks_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checks':checks,'checks_passed':len(checks),'checked_files':checked,'identical_function_class_definitions':len(odefs),'author_source_files_rehashed':len(manifest['checked_files']),'prior_materializer_checks_bound_not_rerun':21,'source_review_passed':True,'blocking_findings':[],'actual_inputs_opened':False,'actual_prepare_or_materialize_called':False,'actual_gate_created':False,'runtime_metadata_maps_followed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'results.json').open('x')as f:json.dump(out,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks_passed':len(checks),'checked_files':len(checked),'identical_definitions':len(odefs),'source_review_passed':True,'full_port_complete':False}))
