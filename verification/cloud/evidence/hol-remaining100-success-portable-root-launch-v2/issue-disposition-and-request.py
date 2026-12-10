"""Root activation preparation; no child dispatch."""
import ast, datetime, hashlib, json, os, shlex, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'; H=E/'hol-remaining100-success-portable-outer-source-v2'
S='cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780'
def raw(p,d):
 b=Path(p).read_bytes(); assert hashlib.sha256(b).hexdigest()==d,str(p); return b
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert len(sys.argv)==2
rp=C/'hol-remaining100-success-portable-outer-root-source-review-v2.json'; rv=json.loads(raw(rp,sys.argv[1]))
assert rv['source_review_passed'] is True and rv['blocking_findings']==[] and rv['execution_authorization'] is False and rv['full_port_complete'] is False
t=json.loads(raw(H/'root-disposition-template.json','ff633cdbddbb293eee8d8b4b06627c5eddbf5220868634bc081de8c9268712ec')); assert len(t)==12 and len(t['checked_files'])==10
pins=dict(t['checked_files'])
for p,d in rv['checked_files'].items():
 assert p not in pins or pins[p]==d,p
 pins[p]=d
pins[str(rp)]=sys.argv[1]
for p,d in pins.items():raw(p,d)
peer=rv['independent_source_review']; assert pins[peer['path']]==peer['sha256']
tree=ast.parse(raw(H/'launcher.py',S)); names={'require','validate_disposition'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,ast.FunctionDef) and n.name in names]
assert {n.name for n in nodes if isinstance(n,ast.FunctionDef)}==names
ns={'Path':Path}; exec(compile(ast.Module(body=nodes,type_ignores=[]),'<exact V2 activation predicates>','exec'),ns)
h={'timestamp':datetime.datetime.fromisoformat,'strict_json':json.loads,'file_bytes':raw}
for p in [E/'hol-remaining100-success-portable-outer-v1',E/'hol-remaining100-success-portable-parts-v1',Path('/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1')]:assert not os.path.lexists(p),str(p)
cmd=json.loads(raw(H/'outer-command-template.json','7c648505dafa0c0af7b739eb85077069f4e5f73f6b4fd2e31aa402d0cc4ae72e')); argv=cmd['argv']; assert len(argv)==9 and argv[-1] is None and argv[5]==str(H/'launcher.py') and argv[6:8]==[S,S]
a=C/'hol-remaining100-success-portable-outer-root-disposition-v2.json'; assert cmd['root_disposition_path']==str(a)
now=datetime.datetime.now(datetime.timezone.utc)
t.update(checked_files=dict(sorted(pins.items())),source_review_passed=True,blocking_findings=[],independent_source_review=peer,one_shot=True,serial_slot_assigned=True,no_intervening_actual_jobs_since_pinned_history=True,issued_utc=now.isoformat())
required=ns['validate_disposition'](t,S,h,now); assert len(required)==9 and all(pins.get(p)==d for p,d in required.items())
with a.open('x') as f:f.write(json.dumps(t,sort_keys=True,indent=2)+'\n')
argv[-1]=sha(a); req={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':10000}
with (E/'hol-remaining100-success-portable-actual-tool-request-v2.json').open('x') as f:f.write(json.dumps(req,sort_keys=True,indent=2)+'\n')
print(json.dumps({'request':req,'activation_sha256':sha(a),'checked_files':len(pins),'required_pins_validated':len(required)}))
