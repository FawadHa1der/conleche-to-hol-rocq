"""Finite source-only final issuer check. Never executes the generated issuer."""
import ast,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-root-post-source-v6';HERE=H/'issuer-v6'
O=E/'persistent-string-promotion-gate-materialization-root-launch-v6'
PINS={
 str(H/'build-source.py'):'6ddc70f9742bb83a62487e05347dd30bdd8cfffdf6bc16b5149e620fd70e2c3f',
 str(E/'persistent-string-promotion-gate-materialization-root-launch-v5/issue-request.py'):'c2384ce7f9d089351aa90503365e0379d8b6215d34fcbf40ce1f97ec8918daba',
 str(HERE/'parameters.resolved.json'):'2d7583cd5e58d4d09893ad9439190e62c12bfdf3680878c67dcb6636e18b1726',
 str(O/'issue-request.py'):'e854952a3bd9a894094eae69a5564e8bce5d011faf04e7701aeb9a3bf4ad0baf',
 str(O/'issue-source-conservation.json'):'b944f50dbcb8cfd3ff587da817d2e9c495ae0b3ec7bf9bc9f44cff9f4e3e5e81',
 str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'):'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a',
 str(C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json'):'8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157',
 str(E/'persistent-string-promotion-gate-materialization-source-v3/command-template.json'):'3ac795447c10d793d7cc78cce2856b572f9ed08441202592a636174edc04019a',
 str(E/'persistent-string-promotion-gate-materialization-source-v3/root-request-template.json'):'d8bb7531395581960ea97b1a324726fbe2f8263c56c74b45ac696bc8cc58edd8',
 str(E/'persistent-string-promotion-capture-v8-source-applicability-v1/source-applicability.json'):'923b00cc3c0a2d1184459d88e4282e20b68c70ee16f9801dc1338a922bf8ae07',
 str(C/'persistent-string-promotion-capture-v8-source-applicability-independent-review-v1.json'):'f7f148523b1995129d4c4bc0e2200a27667e3b63c48ef6fa17ede63b3c617f48',
 str(C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json'):'c8df6b0312d81da02faaf77c90e1af7862b831f35333b3f6f7335271cc92b7cf',
 str(C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v6.json'):'36927c5e212e37dccb47e2d9f1602bc814f33f74223f222e197f55a140d20070'
}
checks=[];raws={}
def ck(value,label):
    assert value,label
    checks.append(label)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def enc(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
for name,sha in PINS.items():
    p=Path(name);s=p.lstat()
    ck(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p and 0<s.st_size<=16*2**20,'finite canonical source/metadata '+p.name)
    raw=p.read_bytes();ck(digest(raw)==sha,'exact SHA '+name);raws[name]=raw
params=json.loads(raws[str(HERE/'parameters.resolved.json')])
new=raws[str(O/'issue-request.py')]
old=raws[str(E/'persistent-string-promotion-gate-materialization-root-launch-v5/issue-request.py')]
report=json.loads(raws[str(O/'issue-source-conservation.json')])
ns={'__name__':'inert_source_checker','__file__':str(H/'build-source.py')}
exec(compile(raws[str(H/'build-source.py')],str(H/'build-source.py'),'exec'),ns)
files,expected=ns['render_issue'](params,{'issue-request.py':old})
ck(files['issue-request.py']==new,'exact frozen generator output')
ck(all(report[k]==v for k,v in expected.items()),'exact conservation projection')
ck(len(report['literal_substitutions'])==14,'exact fourteen closed substitutions')
forward=old.decode()
for i,row in enumerate(report['literal_substitutions']):
    ck(forward.count(row['old'])==row['count'],'exact old literal multiplicity '+str(i))
    forward=forward.replace(row['old'],row['new'])
ck(forward.encode()==new,'fourteen literal delta reconstructs complete candidate')
inverse=new.decode()
for row in reversed(report['literal_substitutions']):
    ck(inverse.count(row['new'])==row['count'],'exact new literal multiplicity '+row['old'][:48])
    inverse=inverse.replace(row['new'],row['old'])
ck(inverse.encode()==old,'inverse substitutions reproduce complete baseline bytes')
ot,nt=ast.parse(old),ast.parse(new);compile(nt,'<inert issuer source>','exec',dont_inherit=True)
od={n.name:n for n in ot.body if isinstance(n,ast.FunctionDef)}
nd={n.name:n for n in nt.body if isinstance(n,ast.FunctionDef)}
ck(set(od)==set(nd)=={'doc','save','ref'},'exact three unchanged helper definitions')
for key in od:ck(ast.dump(od[key])==ast.dump(nd[key]),'unchanged helper '+key)
ck(ast.dump(ast.parse(inverse))==ast.dump(ot),'all syntax conserved after closed literal inverse')
accept=json.loads(raws[str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json')])
ck(accept['actual_full_preparation_accepted']is True and accept['actual_tool_terminal_collected']is True and accept['actual_tool_terminal_exit_code']==0 and type(accept['actual_tool_terminal_exit_code'])is int,'actual completed capture accepted')
ck(accept['proof_acceptance']is accept['full_port_complete']is False,'capture acceptance scope remains false')
ck(accept['input_count']==7719 and accept['input_bytes_per_pass']==1666193488,'actual complete input census')
ck(accept['preparation_result']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'),'sha256':'2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d'},'actual preparation descriptor')
ck(accept['history']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json'),'sha256':'f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f'},'actual prepared history descriptor')
ck(accept['tool_terminal_collection']['path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v8/tool-terminal-collection.json'),'actual V8 collection selected')
app=json.loads(raws[str(C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json')])
ck(app['source_applicability_review_passed']is True and app['blocking_findings']==[],'explicit selected V8 applicability clearance')
request=json.loads(raws[str(E/'persistent-string-promotion-gate-materialization-source-v3/root-request-template.json')])
command=json.loads(raws[str(E/'persistent-string-promotion-gate-materialization-source-v3/command-template.json')])
ck(len(request)==15 and request['proof_acceptance']is request['full_port_complete']is False,'unchanged fifteen-field request template')
ck(len(command['argv'])==9 and command['argv'][-1]is None,'unchanged exact writer dispatch template')
text=new.decode()
for literal in ["assert len(sys.argv)==6", "expected_count<=8190 and expected_bytes<=2*2**30", "st.st_size<=256*2**20", "min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30", "assert len(request)==15", "assert not p.exists()and not p.is_symlink()"]:
    ck(literal in text,'preserved finite runtime condition '+literal)
result={'schema':'persistent_string_promotion_gate_materialization_request_issuer_final_source_checks_v6','source_review_passed':True,'checks':checks,'check_count':len(checks),'checked_files':PINS,'generated_issuer_executed':False,'actual_metadata_accepted_by_this_check':False,'payload_hashes_rechecked':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
raw=enc(result)
with(HERE/'final-source-checks.json').open('xb')as f:f.write(raw)
print(json.dumps({'passed':len(checks),'report':{'path':str(HERE/'final-source-checks.json'),'sha256':digest(raw)},'finite_pins':len(PINS),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
