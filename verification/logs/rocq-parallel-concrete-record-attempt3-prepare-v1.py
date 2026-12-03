from pathlib import Path
import hashlib,json,difflib,re
W=Path.cwd();R=W/'port';L=R/'verification/logs';stem='rocq-parallel-concrete-record-';name='SourcePromiseSelectedRecordInstructions'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,b):
 assert not p.exists(),p
 p.write_text(b)
def js(p,x):save(p,json.dumps(x,indent=2)+'\n')
s=R/'rocq'/(name+'.v');old=s.read_text();assert sha(s)=='5a0e4a6987e2d661ca2c4e7aa508ac61577a785ec422c630acd1748f2f8ae4e6'
archive=L/(stem+'attempt2-'+name+'.v');save(archive,old)
a='Definition put controls actor phase:=';b='Definition put(controls:nat->PC)(actor:nat)(phase:PC):=';assert old.count(a)==1
new=old.replace(a,b);s.write_text(new)
diff=L/(stem+'attempt3-source.diff');save(diff,''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='qualified-attempt2',tofile='typed-attempt3')))
Pold=L/(stem+'firstcheck-proposal-v2.json');p=json.loads(Pold.read_text());p['status']='prepared_bounded_development_attempt3_selected_only';p['new_modules']=[name];p['sources']={name:dict(path=str(s),sha256=sha(s),source_text=new)}
p['retained_local_pairs']['SourcePromiseConcreteRecordStep']=dict(source_sha256='8b3a5fc34fae3b970a2497961f6e51532e336c847b9b8b2fc51322b10672a21b',object_sha256='20d80b5ed983e6c4f75c1caea293e961620c8d04c17bc560aac3dc9ec1b53cce')
for key,suffix in [('log','log'),('receipt','checkpoint.json'),('stdoutstderr','stdoutstderr.log')]:p[key]=str(L/(stem+'firstcheck-attempt3'+('.log' if key=='log' else '-'+suffix)));assert not Path(p[key]).exists()
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time',name]
for f in [Pold,L/(stem+'firstcheck-v2.py'),L/(stem+'firstcheck-attempt2-checkpoint.json'),L/(stem+'firstcheck-attempt2.log'),L/(stem+'firstcheck-attempt2-stdoutstderr.log'),archive,diff]:p['preserved_evidence'][str(f)]=sha(f)
p['development_grant']='Root grants up to three serial Selected-only firstcheck invocations; explicit put binder annotation authorized, further changes proof-body-only; unchanged strict guards; no passed-module rebuild; stop success/resource/monitor or limit; no kernel acceptance.'
p['authorized_annotation']={'before':a,'after':b,'source_before_sha256':sha(archive),'diff':str(diff),'diff_sha256':sha(diff)}
p['preserved_source_statement_and_proof_bytes']=False;p['source_change_scope']='Only explicit put binder types at this attempt; existing body/proofs/other statements byte-unchanged.'
P=L/(stem+'firstcheck-proposal-v3.json');js(P,p)
h=(L/(stem+'firstcheck-v2.py')).read_text().replace('firstcheck-proposal-v2.json','firstcheck-proposal-v3.json').replace(sha(Pold),sha(P));H=L/(stem+'firstcheck-v3.py');save(H,h)
# bounded metadata checks, no compiler invocation
assert new.replace(b,a)==old
for path,digest in p['preserved_evidence'].items():assert sha(path)==digest,path
for n,row in p['retained_local_pairs'].items():
 assert sha(R/'rocq'/(n+'.v'))==row['source_sha256']
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(W/'.proof-native/build'/(n+ext))==row[key]
assert sha(p['strict_builder'])==p['strict_builder_sha256']
assert not(W/'.proof-native/build'/(name+'.vo')).exists()
report={'status':'passed_read_only_bounded_development_prelaunch','proposal_sha256':sha(P),'helper_sha256':sha(H),'source_sha256':sha(s),'annotation_only':True,'retained_concrete_pair_exact':True,'guards_unchanged':p['guard_policy'],'attempt2_preserved':True,'no_compile_executed':True}
js(L/(stem+'prebuild-review-v3.json'),report)
print(json.dumps(report,indent=2))
