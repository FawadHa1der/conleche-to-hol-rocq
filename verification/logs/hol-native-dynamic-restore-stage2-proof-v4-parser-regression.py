"""Synthetic pure-parser/readiness-gate regression checks; never executes the proof driver.
Fixtures are not HOL output or proof evidence. No process, FIFO, memory probe or signals.
"""
from pathlib import Path
import ast,copy,fcntl,hashlib,json,re
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
source=L/'hol-native-dynamic-restore-stage2-proof-v4.py';proposal=L/'hol-native-dynamic-restore-stage2-proof-proposal-v4.json'
assert sha(source)=='ddcce757cbce09445d3390e567aa1aa662ac811d0ec92077d57f88834da2326b'
assert sha(proposal)=='4083a1029d9499e4e46bda5f5ed447a6971f05cd78b0f54ed89c8da4dc736080'
d=json.loads(proposal.read_text());tree=ast.parse(source.read_text())
fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='collect_state_ledger')
assert not any(isinstance(n,(ast.Import,ast.ImportFrom))for n in ast.walk(fn))
ns={'d':d,'re':re,'hashlib':hashlib};exec(compile(ast.Module(body=[fn],type_ignores=[]),'<only pure collector>','exec'),ns)
collect=ns['collect_state_ledger'];tag='[DYNAMIC RESTORE STAGE2 '
def line(label,body):return tag+label+'] '+body
def hx(s):return s.encode().hex()
lines=[line('BEFORE AXIOM',str(i)+' '+hx('synthetic-axiom-'+str(i)))for i in range(3)]
n0=d['expected_prestate']['definitions'];rewrites=d['expected_prestate']['rewrites']
lines.append(line('PRESTATE PASS',f'source_axioms=3 definitions={n0} rewrites={rewrites} types=77 constants=88'))
for name in d['expected_exports']:
 lines.extend([line('EXPECTED',name+' '+hx('synthetic-export')),line('EXPORT',name+' '+hx('synthetic-export'))])
for name in d['expected_declaration_names']:
 lines.extend([line('DECLARATION EXPECTED',name+' '+hx('synthetic-declaration')),line('DECLARATION ACTUAL',name+' '+hx('synthetic-declaration'))])
for name in d['expected_registration_witnesses']:lines.append(line('REGISTRATION WITNESS',name+' '+hx('synthetic-witness')))
lines.extend(line('AFTER AXIOM',str(i)+' '+hx('synthetic-axiom-'+str(i)))for i in range(3))
#18is only a minimal synthetic fixture count, not a claim about generated HOL definitions.
lines.extend(line('NEW DEFINITION',str(i)+' '+hx('synthetic-definition-'+str(i)))for i in range(18))
lines.extend(line('NEW TYPE',str(i)+' '+hx(t['name'])+' '+str(t['arity']))for i,t in enumerate(d['expected_new_types']))
lines.extend(line('NEW CONSTANT',str(i)+' '+hx('synthetic-constant-'+str(i)))for i in range(2))
lines.append(line('STATE DELTA',f'definitions_before={n0} definitions_after={n0+18} new_definitions=18 new_constants=2 new_types=3 declaration_pairs=37 registration_witnesses=46 independent_delta_review_pending=true'))
lines.append(line('EXPORT AUDIT PASS','closed_exports=146 exactly_three_source_axioms=true state_delta_recorded=true'))
base='\n'.join(lines)+'\n';results=[]
def test_parser(name,text,accept):
 try:r=collect(text)
 except (AssertionError,ValueError,UnicodeError):passed=not accept
 else:
  passed=accept
  if accept:assert r['protocol_row_count']==len(lines)and r['all_protocol_rows_classified_and_consumed_once']and r['independent_structural_and_registration_audit_pending']
 assert passed,name;results.append(dict(name=name,expected='accept'if accept else'reject',passed=True))
test_parser('valid-synthetic-ledger',base,True)
test_parser('nonprotocol-banner-allowed','OCaml fixture banner\n'+base,True)
for name,bad in [('unknown-label',line('UNLISTED','61')),('misplaced-prefix','prefix '+line('NEW DEFINITION','18 61')),('malformed-prefix','[DYNAMIC RESTORE STAGE2] bad'),('known-label-malformed-body',line('AFTER AXIOM','not-an-index 61')),('duplicate-pass',lines[-1])]:test_parser(name,base+bad+'\n',False)
test_parser('missing-first-axiom','\n'.join(lines[1:])+'\n',False)
test_parser('changed-ordered-axiom',base.replace(line('AFTER AXIOM','1 '+hx('synthetic-axiom-1')),line('AFTER AXIOM','1 '+hx('different'))),False)
test_parser('bad-definition-index',base.replace(line('NEW DEFINITION','1 '+hx('synthetic-definition-1')),line('NEW DEFINITION','91 '+hx('synthetic-definition-1'))),False)
test_parser('odd-hex',base.replace(line('NEW CONSTANT','0 '+hx('synthetic-constant-0')),line('NEW CONSTANT','0 1')),False)
test_parser('uppercase-hex',base.replace(line('NEW CONSTANT','0 '+hx('synthetic-constant-0')),line('NEW CONSTANT','0 AB')),False)
test_parser('unknown-type',base.replace(hx(d['expected_new_types'][0]['name']),hx('unexpected-type')),False)
test_parser('wrong-delta-count',base.replace('new_constants=2 new_types=3','new_constants=3 new_types=3'),False)
a=lines.copy();a[4],a[5]=a[5],a[4];test_parser('export-order-changed','\n'.join(a)+'\n',False)
#Execute only the top-level readiness if with synthetic hash lookup; no driver body.
gate=next(n for n in tree.body if isinstance(n,ast.If)and isinstance(n.test,ast.Attribute)and isinstance(n.test.value,ast.Name)and n.test.value.id=='a'and n.test.attr=='run_reviewed')
code=compile(ast.Module(body=[gate],type_ignores=[]),'<only readiness conditional>','exec')
fields=['compiled_target_receipt','compiled_target_review','compiled_target_root_review','control_build_receipt','control_compiled_review','control_compiled_root_review']
fixture=copy.deepcopy(d);fixture['status']='reviewed_ready_for_proof';hashes={}
for i,k in enumerate(fields):
 path='/synthetic/'+k;digest=hashlib.sha256(k.encode()).hexdigest();fixture[k]=dict(path=path,sha256=digest);fixture['pinned_files'][path]=digest;hashes[path]=digest
for i,c in enumerate(fixture['pending_prerequisite_outputs']+fixture['pending_controls']):
 for ext in ['cmo','cmi']:
  path='/synthetic/unit'+str(i)+'.'+ext;digest=hashlib.sha256(path.encode()).hexdigest();c[ext]=path;c[ext+'_sha256']=digest;hashes[path]=digest
 c['self_crc']='synthetic-nonempty-crc'
class Args:run_reviewed=True
def test_gate(name,data,accept,actual_hashes=None):
 calls=[]
 def fake_sha(path):calls.append(path);return(actual_hashes if actual_hashes is not None else hashes)[path]
 try:exec(code,{'a':Args(),'d':data,'Path':Path,'re':re,'sha':fake_sha})
 except (AssertionError,KeyError,TypeError,ValueError):passed=not accept
 else:passed=accept
 assert passed,name;results.append(dict(name=name,expected='accept'if accept else'reject',passed=True,synthetic_hash_reads=len(calls)))
test_gate('synthetic-complete-gate',fixture,True)
unready=copy.deepcopy(d);unready['status']='UNREADY synthetic readiness fixture'
test_gate('explicit-unready-state-rejected',unready,False)
for field in fields:
 q=copy.deepcopy(fixture);q[field]=None;test_gate('missing-'+field,q,False)
q=copy.deepcopy(fixture);q[fields[-1]]['extra']='unexpected';test_gate('review-schema-extra-field',q,False)
q=copy.deepcopy(fixture);q[fields[-1]]['path']='relative-review';test_gate('review-relative-path',q,False)
q=copy.deepcopy(fixture);q['pinned_files'].pop(q[fields[-1]]['path']);test_gate('review-not-pinned',q,False)
q=copy.deepcopy(hashes);q[fixture[fields[-1]]['path']]='0'*64;test_gate('review-bytes-changed',copy.deepcopy(fixture),False,q)
q=copy.deepcopy(fixture);q['pending_controls'][1]['cmo_sha256']=None;test_gate('missing-actual-controller-object',q,False)
report=dict(status='PASS synthetic pure-parser and readiness-gate regressions',scope='Only extracted pure collector and readiness conditional executed with synthetic data/hash lookup. No HOL proof, actual driver, process, memory probe, FIFO or signals. Fixture term bytes are not HOL terms or proof evidence; actual generated counts remain unmeasured.',runner_sha256=sha(source),proposal_sha256=sha(proposal),test_source_sha256=sha(__file__),tests=results,test_count=len(results),full_port_complete=False)
p=L/'hol-native-dynamic-restore-stage2-proof-v4-parser-regression.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'tests':len(results),'status':report['status'],'report_sha256':sha(p)}))
