"""Pure generator checks and selected typed assertions; never execute capture/acceptance."""
import ast,copy,datetime,hashlib,json,math,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v6';A=H/'acceptance';O=Path(__file__).parent
checks=[];checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.stat().st_size<=16*2**20;b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def check(n,v):
 assert v,n
 checks.append(n)
def reject(n,fn):
 try:fn()
 except (ValueError,AssertionError,KeyError,TypeError):checks.append(n)
 else:raise AssertionError(n+' accepted')
def select(raw,label):
 t=ast.parse(raw);nodes=[n for n in t.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign))or(isinstance(n,ast.FunctionDef)and n.name!='main')]
 ns={};exec(compile(ast.Module(body=nodes,type_ignores=[]),label,'exec'),ns);assert 'main'not in ns;return ns
graw=read(H/'build-v6.py','7000b1843d5d9ca08110335c9215f0e1d3438d4928be6ecae90fca2201967694');g=select(graw,'<capture generator pure definitions>')
araw=read(A/'build-acceptance.py','6f5cae709294523ebc1a42386eb77f6940324b0efa311531dafa2b8737dc8565');a=select(araw,'<acceptance generator pure definitions>')
check('generator mains excluded and no production modules imported','main'not in g and 'main'not in a)
pending=doc(H/'PARAMETERS.pending.json','55660ab7452b95fb6d91d018a29c0c4e8ddba53544dcdf3b2e3fdf45e0e79704');apending=doc(A/'PARAMETERS.pending.json','8aa2c28b7c610fbb1a14f866b776bbdce91659cec72ae2c18097b05c479475ec')
p=copy.deepcopy(pending)
for k in ('binding','selection_root_review','materializer_root_review'):p[k]['sha256']='a'*64
p.update(expected_input_count=2,expected_input_bytes=13);g['validate_parameters'](p);check('two-input fictional capture parameters accepted',True)
reject('original unresolved capture parameters rejected',lambda:g['validate_parameters'](pending))
for k in ('binding','selection_root_review','materializer_root_review'):
 for value in (None,True,'a'*63):
  bad=copy.deepcopy(p);bad[k]['sha256']=value;reject('capture hash rejects '+k+' '+repr(value),lambda bad=bad:g['validate_parameters'](bad))
for k in ('expected_input_count','expected_input_bytes'):
 for value in (None,True,False,0,2.0,-1,2**40):
  bad=copy.deepcopy(p);bad[k]=value;reject('capture primitive bounded census '+k+' '+repr(value),lambda bad=bad:g['validate_parameters'](bad))
for k in ('execution_authorization','proof_acceptance','full_port_complete'):
 for value in (0,True):
  bad=copy.deepcopy(p);bad[k]=value;reject('capture strict false scope '+k+' '+repr(value),lambda bad=bad:g['validate_parameters'](bad))
bind={k:None for k in g['BINDING_FIELDS']};bind.update(schema='persistent_string_promotion_v8_boundary_bindings_v1',issuer='root',recorded_utc='2030-01-01T00:00:01+00:00',input_refs={str(O/'fictional-a'):'a'*64,str(O/'fictional-b'):'b'*64},proof_acceptance=False,full_port_complete=False)
sel={'schema':'persistent_string_promotion_boundary_selection_root_draft_review_v6','issuer':'root','recorded_utc':'2030-01-01T00:00:02+00:00','binding':p['binding'],'independent_review':{'path':str(g['SELECTION_PEER']),'sha256':'c'*64},'input_count':2,'total_input_bytes_stat_only':13,'post_disposition_command_jobs':7,'declared_worker_groups':467,'declared_control_pids':42,'all_writers_must_be_quiescent_during_physical_capture':True}
for k in ('actual_complete_closure_verified','all_original_payloads_reread','actual_full_preparation_accepted','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):sel[k]=False
mat={'schema':'persistent_string_promotion_boundary_builder_root_source_review_v6','issuer':'root','source_review_passed':True,'blocking_findings':[],'source':p['materializer'],'checked_files':{str(g['MATERIALIZER']):g['MATERIALIZER_SHA']},'output_generation':g['DEST'].name,'recorded_utc':'2030-01-01T00:00:00+00:00'}
for k in ('execution_authorization','actual_full_preparation_accepted','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):mat[k]=False
g['validate_metadata'](p,bind,sel,mat);check('fictional generation metadata accepted without input dereference',True)
for k in ('input_count','total_input_bytes_stat_only','post_disposition_command_jobs','declared_worker_groups','declared_control_pids'):
 for value in (True,float(sel[k]),-1):
  bad=copy.deepcopy(sel);bad[k]=value;reject('selection typed metadata '+k+' '+repr(value),lambda bad=bad:g['validate_metadata'](p,bind,bad,mat))
for k,value in [('all_writers_must_be_quiescent_during_physical_capture',1),('actual_full_preparation_accepted',0),('recorded_utc','2029-01-01T00:00:00+00:00')]:
 bad=copy.deepcopy(sel);bad[k]=value;reject('selection provenance rejects '+k,lambda bad=bad:g['validate_metadata'](p,bind,bad,mat))
for k,value in [('source_review_passed',1),('blocking_findings',['fixture']),('checked_files',{}),('output_generation','old'),('recorded_utc','2031-01-01T00:00:00+00:00')]:
 bad=copy.deepcopy(mat);bad[k]=value;reject('MAT source metadata rejects '+k,lambda bad=bad:g['validate_metadata'](p,bind,sel,bad))
baseline=read(g['OLD']/'prepare.py',g['BASELINES']['prepare.py']).decode();fictional,conservation=g['generate_source'](baseline,p)
def definitions(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
check('fictional capture conserves all25 definitions',len(definitions(baseline))==25 and definitions(baseline)==definitions(fictional)and len(conservation['changed_assignments'])==13)
reject('missing assignment rejects source generation',lambda:g['generate_source'](baseline.replace('EXPECTED_FILES = 4406;',''),p))
reject('duplicate assignment rejects source generation',lambda:g['generate_source'](baseline+'\nEXPECTED_FILES=4406\n',p))
for raw in (b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":1e999}'):reject('capture generator strict JSON '+raw.decode(),lambda raw=raw:g['strict_json'](raw))

ap=copy.deepcopy(apending)
for k in ('command_template','terminal_contract','binding','selected_history'):ap[k]['sha256']='a'*64
ap.update(input_count=2,input_bytes=13);a['validate_parameters'](ap);check('two-input fictional acceptance parameters accepted',True)
reject('acceptance original unresolved parameters rejected',lambda:a['validate_parameters'](apending))
for k in ('command_template','terminal_contract','binding','selected_history'):
 for v in (None,True,'a'*63):
  bad=copy.deepcopy(ap);bad[k]['sha256']=v;reject('acceptance required hash '+k+' '+repr(v),lambda bad=bad:a['validate_parameters'](bad))
for k in ('input_count','input_bytes','leader_count','control_count'):
 for v in (True,False,float(ap[k]),-1,2**40):
  bad=copy.deepcopy(ap);bad[k]=v;reject('acceptance typed census '+k+' '+repr(v),lambda bad=bad:a['validate_parameters'](bad))
for value in ([35992,46479,72360,87689],[35992,46479,64642,72360,73700,87689,None],[True],list(reversed(ap['post_disposition_sessions']))):
 bad=copy.deepcopy(ap);bad['post_disposition_sessions']=value;reject('exact six nonnull sessions reject '+repr(value),lambda bad=bad:a['validate_parameters'](bad))
for k in ('actual_root_request','actual_tool_terminal_collection','actual_outcome'):
 bad=copy.deepcopy(ap);bad[k]={'path':str(O/'fictional'),'sha256':'a'*64};reject('future actual artifact remains unissued '+k,lambda bad=bad:a['validate_parameters'](bad))
for k in ('execution_authorization','proof_acceptance','full_port_complete'):
 bad=copy.deepcopy(ap);bad[k]=0;reject('acceptance strict false authority '+k,lambda bad=bad:a['validate_parameters'](bad))
abase=read(a['BASELINE'],a['BASELINE_SHA']).decode();atext,acon=a['generate_source'](abase,ap)
check('fictional acceptance only27 literal changes all4 definitions unchanged',acon['literal_replacement_count']==27 and len(definitions(abase))==4 and definitions(abase)==definitions(atext)and acon['all_other_AST_unchanged']is True)
reject('changed acceptance baseline rejected',lambda:a['generate_source'](abase+'\n',ap))
# The acceptance helper is top-level executable. Only canonical and specifically
# selected assertion ASTs below run, with wholly fictional local values.
at=ast.parse(atext);canonical=next(n for n in at.body if isinstance(n,ast.FunctionDef)and n.name=='canonical')
ns={'json':json};exec(compile(ast.Module(body=[canonical],type_ignores=[]),'<acceptance canonical only>','exec'),ns)
check('acceptance canonical comparison separates bool int float',len({ns['canonical'](x)for x in (False,0,0.0)})==3)
selected=[n for n in at.body if isinstance(n,ast.Assert)and ast.get_source_segment(atext,n).startswith('assert all(type(outcome[k]) is int')]
check('only unchanged primitive outcome census assertion selected',len(selected)==1)
code=compile(ast.Module(body=selected,type_ignores=[]),'<acceptance primitive census assertion only>','exec')
def census(outcome):exec(code,{'outcome':outcome})
outcome={k:2 for k in ('captured_input_count','second_full_read_count','final_identity_check_count','captured_input_bytes')};census(outcome);check('fictional primitive outcome census accepted',True)
for k in outcome:
 for v in (True,2.0):
  bad=dict(outcome);bad[k]=v;reject('acceptance outcome primitive integer '+k+' '+repr(v),lambda bad=bad:census(bad))
rowasserts=[n for n in ast.walk(at)if isinstance(n,ast.Assert)and ast.get_source_segment(atext,n).startswith("assert type(row['bytes_observed']) is int")]
check('only unchanged journal primitive-size assertion selected',len(rowasserts)==1)
rowcode=compile(ast.Module(body=rowasserts,type_ignores=[]),'<acceptance journal primitive sizes only>','exec')
def rowcheck(v,s):exec(rowcode,{'row':{'bytes_observed':v},'inv':{'identity':{'size':s}}})
rowcheck(1,1);check('fictional journal byte census accepted',True)
for v,s in [(True,1),(1,True),(1.0,1),(1,1.0),(2,1)]:reject('journal typed bytes '+repr((v,s)),lambda v=v,s=s:rowcheck(v,s))
for raw,label in [(graw,'capture'),(araw,'acceptance')]:
 t=ast.parse(raw);main=next(n for n in t.body if isinstance(n,ast.FunctionDef)and n.name=='main');seg=ast.get_source_segment(raw.decode(),main)
 check(label+' generator validates parameters before metadata or source output',seg.index('validate_parameters(parameters)')<seg.index('validate_metadata(parameters')<seg.index('payloads =')<seg.index("open('xb')"))
read(__file__)
result={'schema':'promotion_capture_v6_independent_scaffold_checks_v1','reviewer':'gen5_actual_peer_resume','checks':checks,'checks_passed':len(checks),'checked_files':checked,'all_tests_fictional_and_in_memory':True,'actual_generator_main_called':False,'actual_capture_or_acceptance_executed':False,'actual_runtime_payloads_or_maps_followed':False,'source_review_passed':False,'blocking_findings':[],'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'scope':'Exact pinned generator definitions selected without main, tiny two-input fictional metadata, candidate strings parsed without execution, and isolated canonical/typed assertions. Final concrete source and author freeze remain required.'}
with(O/'scaffold-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks_passed':len(checks),'checked_files':len(checked),'final_source_review_passed':False,'full_port_complete':False}))
