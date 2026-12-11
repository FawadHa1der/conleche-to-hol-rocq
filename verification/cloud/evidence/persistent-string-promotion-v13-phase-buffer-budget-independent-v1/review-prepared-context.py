"""Independent tiny fictional contract probes; no MAT/runtime invocation."""
import ast,copy,hashlib,json,pathlib
E=pathlib.Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');H=E/'persistent-string-promotion-boundary-prepared-context-source-v1';OWN=pathlib.Path(__file__).parent
p=H/'prepared_context.py';source=p.read_bytes();assert hashlib.sha256(source).hexdigest()=='e6377104111f3a270f5811aa22ef4f5d77ad5de60442de7d25ad98e82507a94e'
candidate=(H/'candidate.json').read_bytes();assert hashlib.sha256(candidate).hexdigest()=='7f5b48cadc5029b1e5cb9cb52cde7c9968ab4eb85a70ba7385c2ff5fab2ec0f8'
def require(v,m):
 if not v:raise ValueError(m)
def encode(v):return(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
def digest(v):return hashlib.sha256(v).hexdigest()
class Memory:pass
def snapshot(m):require(m.snapshot_token==id(m),'fictional snapshot token');return m
ns={'require':require,'encode':encode,'digest':digest,'Memory':Memory,'prepared_snapshot':snapshot}
tree=ast.parse(source);assert {n.name for n in tree.body if isinstance(n,ast.FunctionDef)}=={'seal_prepared_context','reuse_prepared_context'}
exec(compile(tree,'<exact frozen prepared context fragment>','exec'),ns)
def fixture(existing_history=False):
 m=Memory();m.snapshot_token=id(m);history={'jobs':[]};history_bytes=encode(history);buffers={'/fictional/a':b'original fixture bytes'}
 if existing_history:buffers['/fictional/history']=history_bytes
 binding={'input_refs':{p:digest(b)for p,b in buffers.items()},'metadata':'fixed'};m.buffers=dict(buffers);m.buffers['/fictional/history']=history_bytes;m.pins={p:digest(b)for p,b in m.buffers.items()}
 result={'complete_input_refs':dict(m.pins),'history':history,'history_ref':{'path':'/fictional/history','sha256':digest(history_bytes)}}
 returned=(result,m,{'scope':'checked'},{'scope':'legacy'},{'plan':1},{'base':1},{'previous':1})
 return binding,buffers,returned
checks=[]
for old in(False,True):
 b,buf,r=fixture(old);assert ns['seal_prepared_context'](b,buf,r)is r;assert ns['reuse_prepared_context'](b,buf,r)is r;checks.append('same tuple succeeds with '+('existing'if old else'generated')+' history')
def refuses(label,change):
 b,buf,r=fixture();ns['seal_prepared_context'](b,buf,r);args=change(b,buf,r)
 try:ns['reuse_prepared_context'](*(args or(b,buf,r)))
 except ValueError:checks.append(label)
 else:raise AssertionError('accepted '+label)
refuses('equal copied tuple',lambda b,buf,r:(b,buf,tuple(list(r))))
refuses('equal copied binding',lambda b,buf,r:(copy.deepcopy(b),buf,r))
refuses('equal copied buffer map',lambda b,buf,r:(b,dict(buf),r))
refuses('changed binding field',lambda b,buf,r:b.update(metadata='changed'))
refuses('changed prepared result',lambda b,buf,r:r[0].update(extra=True))
refuses('replaced caller byte object only',lambda b,buf,r:buf.update({'/fictional/a':bytes(bytearray(buf['/fictional/a']))}))
refuses('added caller input',lambda b,buf,r:buf.update({'/fictional/extra':b'x'}))
refuses('changed memory pin',lambda b,buf,r:r[1].pins.update({'/fictional/a':'0'*64}))
refuses('changed generated history bytes',lambda b,buf,r:r[1].buffers.update({'/fictional/history':b'changed'}))
refuses('changed snapshot token',lambda b,buf,r:setattr(r[1],'snapshot_token',-1))
b,buf,r=fixture();ns['seal_prepared_context'](b,buf,r)
try:ns['seal_prepared_context'](b,buf,r)
except ValueError:checks.append('resealing rejected')
else:raise AssertionError('resealing accepted')
# Contract limit: both retained dictionaries are mutable aliases. This probe
# changes equal bytes in both maps without touching any seal attributes.
b,buf,r=fixture();ns['seal_prepared_context'](b,buf,r);original=buf['/fictional/a'];replacement=bytes(bytearray(original));assert replacement==original and replacement is not original
buf['/fictional/a']=replacement;r[1].buffers['/fictional/a']=replacement
accepted=ns['reuse_prepared_context'](b,buf,r)is r
report={'schema':'promotion_v13_prepared_context_independent_contract_probe_v1','source':{'path':str(p),'sha256':digest(source)},'candidate':{'path':str(H/'candidate.json'),'sha256':digest(candidate)},'positive_and_negative_checks':checks,'check_count':len(checks),'coordinated_equal_byte_replacement_accepted':accepted,'scope':'Actual frozen fragment executed only against small fictional Memory and snapshot stubs. No real MAT/provider/input maps or runtime entrypoint. Correct same-tuple/generated-history/map/digest rejections checked; whole integrated prepared/provider phase remains unreviewed.','finding':'Seal retains the original mutable buffer-map object, but no independent per-path original byte-object references. Replacing one immutable byte value with an equal distinct object in BOTH caller buffers and Memory.buffers passes reuse. No digest/proof bypass is established; however standalone original-byte-identity preservation is conditional on reviewed callers not mutating both maps. Integration owner identity validation may reject it, or source can retain a shallow immutable path/byte-reference tuple without copying bytes.','standalone_original_byte_identity_guarantee_proved':not accepted,'integration_source_cleared':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(OWN/'prepared-context-review.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'check_count':len(checks),'coordinated_equal_byte_replacement_accepted':accepted,'integration_source_cleared':False,'full_port_complete':False},sort_keys=True))
