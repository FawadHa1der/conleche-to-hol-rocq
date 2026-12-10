"""Independent V3 integration contracts with fictional metadata/files only."""
import ast,copy,datetime,hashlib,json,tempfile
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');C=E.parent;A=E/'persistent-string-promotion-boundary-preparation-source-v3';I=E/'persistent-string-promotion-boundary-preparation-independent-source-v3'
def read(p,d):b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;return b
source=read(A/'prepare.py','b12244a4741754dbd3a8951d2af63b61f8b56832c55fb5428c16041f1ebc5046');n={'__name__':'_independent_capture_v3'};exec(compile(source,str(A/'prepare.py'),'exec'),n)
cases=[]
def test(name,fn,error=None):
 try:fn()
 except (ValueError,AssertionError,TypeError,KeyError,FileExistsError)as e:
  assert error is not None and error in str(e),(name,str(e));cases.append({'name':name,'expected':'refusal','error':str(e)})
 else:assert error is None,name;cases.append({'name':name,'expected':'acceptance_or_static_assertion'})
def ok(v):assert v
cmd=json.loads(read(A/'command-template.json','800e4bd4fd323bfe2be03d92981bac261e23dc9c08bb39066bd6790cdea0573e'))
request=json.loads(read(A/'root-request-template.json','fd3f93ad79d540018d147e29bb8fb9a091395799f29999d2b0bbcf2baead963d'))
terminal=json.loads(read(A/'terminal-collection-contract.json','7ca8b1b0a4a246c52149ea3ef760fe4819d61bb0cfab296a69b3b76a717d1bb2'))
test('request exact10 fields with future root issuance',lambda:ok(set(request)==set(n['REQUEST_FIELDS'].split())and len(request)==10 and request['issued_utc']is None and request['runner_root_source_review']['sha256']is None))
test('request binds exactV4 source and clearance',lambda:ok(request['materializer']==n['ref'](E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py','b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5')and request['materializer_root_source_review']==n['ref'](C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json','d657df551550ef62c3e70bd04081f4b465ae93f7394028297e53042bd76f3fec')))
test('request binds exact reviewed finite selection',lambda:ok(request['binding']==n['ref'](E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json','f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284')))
test('source and root-review generation fixedV3',lambda:ok(request['source']==n['ref'](A/'prepare.py',hashlib.sha256(source).hexdigest())and request['runner_root_source_review']['path']==str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v3.json')))
test('all source request/command proof execution flags inert',lambda:ok(request['proof_acceptance']is request['full_port_complete']is False and all(cmd[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))))
test('reviewed nine argv and duplicate source hash map to exact main args',lambda:ok(len(cmd['argv'])==9 and cmd['argv'][:4]==[n['PYTHON'],'-I','-B','-c']and cmd['argv'][5:]==[str(n['SELF']),hashlib.sha256(source).hexdigest(),hashlib.sha256(source).hexdigest(),None]))
test('actual expected command originates template',lambda:ok('never inferred from collected command'in terminal['expected_argv_origin']and cmd['root_request_path']==str(n['REQUEST'])))
test('full11 collection schema fields generation and completion retained',lambda:ok(terminal['collection_schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'and len(terminal['collection_fields'])==len(set(terminal['collection_fields']))==11 and terminal['all_start_poll_terminal_returns_required']is True and terminal['terminal_exit_code_required']==0 and terminal['collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v3/tool-terminal-collection.json')))
test('exact20 outcome belongs new exclusive attempt',lambda:ok(len(terminal['successful_outcome_fields'])==20 and terminal['outcome_path']==str(E/'persistent-string-promotion-boundary-preparation-v3/outcome.json')))
test('selected limits and census exactly fixed',lambda:ok((n['MAX_FILES'],n['MAX_LEAF'],n['MAX_TOTAL'],n['EXPECTED_FILES'],n['EXPECTED_BYTES'])==(8192,268435456,2147483648,2988,1343321300)))
# Real, hash-checked frozen V4 source is evaluated only as definitions; its actual prepare is called only with an empty fictional binding.
v4=read(n['MATERIALIZER'],n['MATERIALIZER_SHA']);v4n={'__name__':'_v4_source_contract'};exec(compile(v4,str(n['MATERIALIZER']),'exec'),v4n)
test('V4 output/history generation agrees with exact wrapper encoding',lambda:ok(str(n['DEST'])==v4n['OUTPUT']and str(n['DEST']/'post-disposition-history.json')==v4n['HISTORY_PATH']))
test('V4 schemas and complete return wrapper stay unchanged',lambda:ok(len(n['PREPARATION_FIELDS'].split())==14 and len(n['BINDING_FIELDS'].split())==17))
test('oldV3 materializer bytes refused before compile',lambda:n['full_prepare'](read(E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py','723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f'),{},{}),'exact reviewed V3 source buffer')
test('exactV4 full prepare refuses empty fictional binding',lambda:n['full_prepare'](v4,{},{}),'finite root boundary bindings: exact fields')
# Complete fictional selected-input inventory; the FS adapter provides metadata only.
pins={str(n['ROOT']/('fixture-v3-'+str(i))):'a'*64 for i in range(2988)};sizes={p:400000 for p in pins};sizes[next(iter(sizes))]+=1343321300-sum(sizes.values());visits=[]
def fake_inspect(p,d):visits.append(str(p));return {'path':str(p),'expected_sha256':d,'identity':{'size':sizes[str(p)]},'ancestors':{}}
old_inspect=n['inspect_leaf'];n['inspect_leaf']=fake_inspect
try:
 test('all2988 fictional entries visited including final addition',lambda:ok(n['preflight'](pins)[1]==1343321300 and len(visits)==2988))
 for label,count in [('old2833',2833),('one omitted',2987)]:
  visits.clear();subset=dict(list(pins.items())[:count])
  test(label+' count refuses before metadata',lambda subset=subset:n['preflight'](subset),'exact finite2808 input map');test(label+' did not touch metadata',lambda:ok(not visits))
 sizes[next(iter(sizes))]-=1;test('onebyte short total refused at correct count',lambda:n['preflight'](pins),'exact selected input byte census')
finally:n['inspect_leaf']=old_inspect
records=[{'recorded_utc':'2030-01-01T00:00:00Z'}for _ in range(3)]
for i,label in enumerate(('binding','capture rootclearance','materializer rootclearance')):
 changed=copy.deepcopy(records);changed[i]['recorded_utc']='2030-01-01T00:00:02Z'
 test('issuance before '+label+' refused',lambda changed=changed:n['request_chronology']({'issued_utc':'2030-01-01T00:00:01Z'},*changed,'2030-01-01T00:00:03Z'),'request chronology')
test('future issuance refused',lambda:n['request_chronology']({'issued_utc':'2030-01-01T00:00:04Z'},*records,'2030-01-01T00:00:03Z'),'request chronology')
test('provenance chronology has no capture TTL',lambda:n['request_chronology']({'issued_utc':'2030-01-01T00:00:01Z'},*records,'2031-01-01T00:00:00Z'))
# Both complete physical reads on a disposable fictional binary and exclusive output behavior.
with tempfile.TemporaryDirectory(prefix='capture-v3-independent-',dir='/tmp')as temp:
 t=Path(temp);p=t/'input';raw=b'fictional opaque'+bytes(range(256));p.write_bytes(raw);d=hashlib.sha256(raw).hexdigest()
 kept,a,snapshot=n['read_leaf'](p,d,True);none,b,snapshot2=n['read_leaf'](p,d,False,snapshot)
 test('retained first and streamed second bytes fully agree',lambda:ok(kept==raw and none is None and a==b and snapshot==snapshot2))
 n['check_identity'](p,snapshot)
 out=t/'exclusive';n['write_bytes'](out,b'first');test('exclusive output overwrite refuses',lambda:n['write_bytes'](out,b'second'),'File exists');test('old output unchanged after refusal',lambda:ok(out.read_bytes()==b'first'))
 p.write_bytes(raw+b'changed');test('mutation before second read refuses exact original identity',lambda:n['read_leaf'](p,d,False,snapshot),'pre-open identity differs')
# Production orchestration calls exact prepare once and every original pin twice before all final identities/output.
tree=ast.parse(source);defs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)};full=ast.unparse(defs['full_prepare']);main=ast.unparse(defs['main'])
test('production invokes exact authenticated prepare once without rewriting inputs',lambda:ok(full.count("module['prepare'](binding, buffers)")==1 and 'sorted('not in full and 'materialize('not in full))
test('both byte loops traverse full original input_refs',lambda:ok(main.count("for p, d in sorted(binding['input_refs'].items()):")==2))
test('preflight then exactprepare then full reread then all identities then exclusive outputs',lambda:ok(main.index('inventory, total = preflight(')<main.index('result, history_raw, result_raw = full_prepare(')<main.index("ATTEMPT / 'second-pass.jsonl'")<main.index('for p, snapshot in inventory.items():')<main.index('DEST.mkdir(exist_ok=False)')))
test('result history exact destination and input map equation precede writes',lambda:ok("result['history_ref'] == history_ref"in full and "complete == {**original, history_ref['path']: history_ref['sha256']}"in full))
r={'schema':'persistent_string_promotion_capture_v3_independent_checks_v1','source_sha256':hashlib.sha256(source).hexdigest(),'independent_case_count':len(cases),'cases':cases,'actual_binding_or_payload_read':False,'full_prepare_accepted':False,'full_prepare_or_predicates_substituted':False,'proof_acceptance':False,'full_port_complete':False}
p=I/'independent-results.json';p.open('x').write(json.dumps(r,sort_keys=True,indent=2)+'\n');print(json.dumps({'independent_cases':len(cases),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
