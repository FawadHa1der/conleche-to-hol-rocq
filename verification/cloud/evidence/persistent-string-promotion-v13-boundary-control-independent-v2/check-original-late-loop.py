"""Test only the unchanged late-ref loop with in-memory metadata callbacks."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';O=Path(__file__).parent
pins_checked={}
def source(path,expected):
 raw=path.read_bytes();assert len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==expected;pins_checked[str(path)]=expected;return raw
issuer_path=E/'persistent-string-promotion-final-boundary-review-root-launch-v8/issue-capsule.py'
issuer=source(issuer_path,'e283c49485e00c3a28e6361d5cbba2e63fb008e4d76d64cc784f4a165de732b1')
template_path=E/'persistent-string-promotion-final-boundary-review-source-v6/capsule-template.json'
template_raw=source(template_path,'5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e');original=json.loads(template_raw)
slots=('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence')
loops=[n for n in ast.parse(issuer).body if isinstance(n,ast.For)and isinstance(n.target,ast.Name)and n.target.id=='k'and isinstance(n.iter,ast.Tuple)and tuple(ast.literal_eval(n.iter))==slots]
assert len(loops)==1
loop=loops[0];loop_source=ast.get_source_segment(issuer.decode(),loop)
fixed=[k for k in slots if original[k]['sha256']is not None];late=[k for k in slots if original[k]['sha256']is None]
assert fixed==['source','original_binding']and len(late)==9
buffers={}
for k in fixed:
 ref=original[k];buffers[ref['path']]=source(Path(ref['path']),ref['sha256'])
for k in late:
 path=original[k]['path'];buffers[path]=(json.dumps({'fixture':'fictional in-memory late metadata, never written','slot':k},sort_keys=True)+'\n').encode()
expected={p:hashlib.sha256(raw).hexdigest()for p,raw in buffers.items()}
compiled=compile(ast.Module(body=[loop],type_ignores=[]),'<exact original late descriptor loop only>','exec',dont_inherit=True,optimize=0)
checks=[]
def run(data):
 pins=dict(expected);template=copy.deepcopy(original);reads=[]
 def read(path,sha=None):
  reads.append((path,sha));raw=data[path];digest=hashlib.sha256(raw).hexdigest()
  assert sha is None or sha==digest
  assert path not in pins or pins[path]==digest
  pins[path]=digest;return raw
 def ref(path):return {'path':path,'sha256':pins[path]}
 exec(compiled,{'template':template,'read':read,'ref':ref})
 return template,pins,reads
filled,pins,reads=run(buffers)
assert len(reads)==11 and len(pins)==11;checks.append('exact11 loop reads')
assert sum(sha is None for _,sha in reads)==9;checks.append('exact9 late None arguments')
assert all(filled[k]=={'path':original[k]['path'],'sha256':expected[original[k]['path']]}for k in slots);checks.append('all11 refs become exact path/hash')
assert all(original[k]['sha256']is None for k in late);checks.append('source template stays late-unbound')
for k in late:
 bad=dict(buffers);path=original[k]['path'];bad[path]+=b'tampered'
 try:run(bad)
 except AssertionError:checks.append('prior pin conflict rejects late '+k)
 else:raise AssertionError('changed late metadata accepted '+k)
for k in fixed:
 bad=dict(buffers);path=original[k]['path'];bad[path]+=b'tampered'
 try:run(bad)
 except AssertionError:checks.append('fixed source hash rejects '+k)
 else:raise AssertionError('changed fixed metadata accepted '+k)
record={'schema':'promotion_v13_boundary_original_late_loop_independent_check_v1','check_count':len(checks),'checks':checks,'checked_source_files':pins_checked,'exact_original_loop_sha256':hashlib.sha256(loop_source.encode()).hexdigest(),'fixed_sha_fields':fixed,'late_null_sha_fields':late,'scope':'Only the exact original eleven-ref loop with fictional in-memory late metadata and hash/conflict callbacks; no original issuer top-level or original physical read helper executed. Two fixed predecessor source/control leaves were authenticated as bounded metadata.','original_operational_consumer_called':False,'actual_control_invoked':False,'actual_acceptance_created':False,'payload_or_provider_operation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'late-loop-checks.json').open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks':len(checks),'report_sha256':hashlib.sha256((O/'late-loop-checks.json').read_bytes()).hexdigest(),'actual_control_invoked':False,'full_port_complete':False},sort_keys=True))
