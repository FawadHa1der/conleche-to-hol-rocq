"""Independent tests of selected provider source using owned fictional buffers only."""
import ast,hashlib,json,sys
from pathlib import Path
SOURCE=Path(sys.argv[1]);EXPECTED=sys.argv[2];OUT=Path(__file__).parent
raw=SOURCE.read_bytes();assert len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==EXPECTED
tree=ast.parse(raw);assert all(isinstance(n,(ast.Expr,ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef,ast.ClassDef))for n in tree.body)
ns={'__name__':'_independent_selected_provider'};exec(compile(tree,'<selected-provider-source>','exec'),ns)
stream=SOURCE.parent/'stream-verifier/stream_verifier.py';vr=stream.read_bytes();assert hashlib.sha256(vr).hexdigest()=='4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48'
fixture_raw=(OUT/'owned_fixtures.py').read_bytes();fx={'__name__':'_independent_owned_fixtures'};exec(compile(fixture_raw,'<owned-independent-fixtures>','exec'),fx)
checks=[];held_exceptions=[]
def need(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def reject(label,call,message=None):
 try:call()
 except (ValueError,KeyError,TypeError,RuntimeError,AttributeError)as error:
  if message is not None:need(message in str(error),label+' exact failure reason')
  checks.append(label);return error
 raise AssertionError('accepted negative '+label)
def make(variant='success',phase='guard.validate'):
 f=fx['fixture'](ns,vr,variant);f['provider'].begin_phase(phase);return f
def gscope(f,tag=None):
 tag=tag or fx['TAGS'][0];return f['provider'].open_g7_map(tag,f['policy']['G7']['map_contexts'][tag]['source_record'],f['maps'][tag])
def wscope(f,tag=None):
 tag=tag or fx['W1'];return f['provider'].open_whole_map(tag,f['policy']['whole_map_contexts'][tag]['source_record'],f['whole_maps'][tag])
def complete_g7(f):
 for tag in fx['TAGS']:
  scope=gscope(f,tag);view=scope.represented_refs
  need(dict(view)=={f['logical']:f['maps'][tag][f['logical']]},'closed represented subset '+tag)
  need(scope.file(f['logical'],f['maps'][tag][f['logical']])==f['maps'][tag][f['logical']],'existing SHA witness '+tag)
  result=scope.finish();need(result['complete_represented_coverage']is True and not dict(view),'completed coverage and cleared view '+tag)
def complete_whole(f,tag):
 scope=wscope(f,tag)
 for path,h in dict(scope.represented_refs).items():need(scope.file(path,h)==h,'whole SHA only '+tag)
 need(scope.finish()['complete_represented_coverage']is True,'whole scope coverage '+tag)
def replay(f):return f['provider'].fixed_post_replay(f['capsule'],f['physical_captured'],f['captured'])
f=make(phase='materializer.prepare');owner=f['owner'];provider=f['provider']
need(len(owner._phases['materializer.prepare']['whole_refs'])==2,'both whole concatenations authenticated at phase start')
need(all(p not in owner._pins and p not in owner._buffers for p in (f['whole_path'],f['whole2_path'],f['logical'])),'logical witnesses absent from physical pins and buffers')
complete_g7(f)
scope=wscope(f);physical=fx['Snapshot'](f);reader=scope.reader(physical)
need(reader.file(f['anchor']['path'],f['anchor']['sha256'])==f['anchor']['sha256'],'current physical file delegates unchanged')
need(reader.lines(f['anchor']['path'])==['owned physical line'],'real one-argument lines interface')
need(reader.json(f['data']['path'],f['data']['sha256'])=={'owned':True},'original-origin physical JSON delegates')
need(reader.file(f['whole_path'],fx['sha'](f['whole']))==fx['sha'](f['whole']),'exact represented whole file witness')
need(not any(call[1]==f['whole_path']for call in physical.calls),'whole witness never reaches physical observation reader')
scope.finish();complete_whole(f,fx['W2'])
post=replay(f);need(post['checked']is True and post['proof_acceptance']is False,'fixed owned replay receives real reconstructed bytes')
need(owner._derived is None and owner._derived_charge==0 and f['whole_path']not in owner._buffers,'success removes derived aliases and physical cache remains unchanged')
summary=provider.finish_phase();need(summary['phases']['materializer.prepare']['completed']is True and owner._work==0,'complete prepare phase releases temporary work')
need(ns['make_provider'](owner,vr)is provider,'same shared provider factory instance reused')
need(provider.assert_same_physical_map(f['pins'],f['buffers'])['same_physical_map_and_byte_objects']is True,'same byte-object ownership continuation')
copied=dict(f['buffers']);key=next(iter(copied));copied[key]=bytes(bytearray(copied[key]))
reject('equal copied bytes cannot replace same-object owner',lambda:provider.assert_same_physical_map(f['pins'],copied))
provider.begin_phase('materializer.validate');complete_g7(f);complete_whole(f,fx['W1']);replay(f)
summary=provider.finish_phase();need(set(summary['phases'])=={'materializer.prepare','materializer.validate'}and all(v['completed']for v in summary['phases'].values()),'same owner has exactly completed prepare then validate phases')
need(len(owner._exports)==4 and len(owner._exports)<=8,'returned post and summary graphs retained in finite permanent ledger')
need(owner.accounting()['charged_bytes']==owner._physical_bytes+owner._index,'no hidden derived or temporary charge after success')
# Each independent refusal gets a new private fictional owner.
f=make();s=gscope(f);reject('missing G7 coverage poisons',s.finish);need(f['owner']._poisoned,'missing G7 coverage poison retained')
f=make();s=gscope(f);s.file(f['logical'],f['maps'][fx['TAGS'][0]][f['logical']]);s.finish()
reject('duplicate completed G7 tag refuses',lambda:gscope(f));need(f['owner']._poisoned,'duplicate G7 tag poison')
f=make();wrong=dict(f['maps'][fx['TAGS'][0]]);wrong['/fictional/replayed']=fx['sha'](b'other')
reject('complete G7 map mismatch refuses',lambda:f['provider'].open_g7_map(fx['TAGS'][0],f['policy']['G7']['map_contexts'][fx['TAGS'][0]]['source_record'],wrong))
f=make();ref=dict(f['policy']['G7']['map_contexts'][fx['TAGS'][0]]['source_record']);ref['sha256']='0'*64
reject('G7 source authority mismatch refuses',lambda:f['provider'].open_g7_map(fx['TAGS'][0],ref,f['maps'][fx['TAGS'][0]]))
f=make('bad_crc');error=reject('bad owned gzip fails before any digest witness',lambda:gscope(f));held_exceptions.append(error)
need(f['owner']._verified_g7 is None and f['owner']._scope is None and f['owner']._poisoned and f['owner']._work==48*2**20,'failed full archive verification retains charged work and no witness scope')
f=make();s=wscope(f);reject('missing whole coverage refuses',s.finish);need(f['owner']._poisoned,'missing whole coverage poison')
f=make();reject('MAT-only map disallowed in guard phase',lambda:wscope(f,fx['W2']))
f=make();wrong=dict(f['whole_maps'][fx['W1']]);wrong.pop(f['anchor']['path'])
reject('whole map complete authority required',lambda:f['provider'].open_whole_map(fx['W1'],f['policy']['whole_map_contexts'][fx['W1']]['source_record'],wrong))
f=make();s=wscope(f);bound=fx['BoundOnly'](f);reader=s.reader(bound)
need(not hasattr(reader,'file'),'BoundOnly view does not invent file interface')
need(reader.bind(f['anchor']['path'],f['anchor']['sha256'],retain=False,gate=False)is None and bound.calls[-1][-1]=={'retain':False,'gate':False},'BoundOnly physical flags forwarded unchanged')
need(reader.bind(f['whole_path'],fx['sha'](f['whole']),retain=False,gate=False)is None,'whole bind permits digest-only non-gate usage')
s.finish()
for method in ('raw','doc','read','json','lines'):
 f=make();s=wscope(f);reader=s.reader(fx['Snapshot'](f));whole_ref={'path':f['whole_path'],'sha256':fx['sha'](f['whole'])}
 call=(lambda:getattr(reader,method)(whole_ref))if method in('raw','doc')else(lambda:getattr(reader,method)(f['whole_path']))
 reject('whole '+method+' never uses generic raw fallback',call)
for kwargs in ({'retain':True},{'retain':False,'gate':True},{'retain':0},{'retain':False,'gate':0},{}):
 f=make();s=wscope(f);reader=s.reader(fx['BoundOnly'](f))
 reject('invalid whole bind flags '+repr(kwargs),lambda:reader.bind(f['whole_path'],fx['sha'](f['whole']),**kwargs))
f=make();s=wscope(f);reader=s.reader(fx['Snapshot'](f))
reject('G7 selected member has no raw fallback through whole view',lambda:reader.raw({'path':f['logical'],'sha256':f['maps'][fx['TAGS'][0]][f['logical']]}))
f=make();s=gscope(f);reject('fixed replay cannot overlap live map scope',lambda:replay(f));need(f['owner']._poisoned,'overlap poisons shared owner')
for variant in ('exception','alias','result_mismatch'):
 f=make(variant);error=reject('owned replay '+variant+' fails closed',lambda:replay(f));held_exceptions.append(error)
 o=f['owner'];need(o._poisoned and o._derived is not None and o._derived_charge==len(f['whole'])and o._work==48*2**20,'retained traceback and derived reservation stay charged '+variant)
 need(o._derived==f['whole']and f['whole_path']not in o._buffers,'retained real bytes never enter physical buffers '+variant)
 reject('poison blocks replacement factory '+variant,lambda:ns['make_provider'](o,vr))
 reject('poison blocks next summary '+variant,f['provider'].summary)
 reject('poison blocks phase reentry '+variant,lambda:f['provider'].begin_phase('materializer.prepare'))
 need(o.accounting()['poisoned']is True,'poison accounting remains inspectable '+variant)
f=make();replay(f);reject('one fixed replay per phase',lambda:replay(f))
f=make();bad=dict(f['capsule']);bad['owned_flag']=0
reject('capsule bool-int confusion rejects before replay',lambda:f['provider'].fixed_post_replay(bad,f['physical_captured'],f['captured']))
f=make();reject('incomplete phase refuses final summary',f['provider'].finish_phase);need(f['owner']._poisoned,'incomplete phase poison')
f=fx['fixture'](ns,vr);results=[f['provider'].summary()for _ in range(8)]
need(len(f['owner']._exports)==8 and all(any(x is r for x in f['owner']._exports)for r in results),'eight escaped summaries retained in charged owner')
reject('ninth summary fails before unbounded export',f['provider'].summary);need(f['owner']._poisoned and f['owner']._work==48*2**20,'export-cap failure keeps work charged')
f=fx['fixture'](ns,vr);accounting=[f['owner'].accounting()for _ in range(128)]
need(len(f['owner']._accounting_exports)==128,'accounting returns are retained and finite')
reject('129th accounting export refuses',f['owner'].accounting)
reject('construction reserve refuses before allocating huge buffers',lambda:ns['_physical_preflight']({'/fictional/a':'0'*64},{'/fictional/a':b'x'},2**31,0))
reject('public owner factory rejects fictional production authority',lambda:ns['create_owner'](f['pins'],f['buffers']))
need(all(e.__traceback__ is not None for e in held_exceptions),'actual thrown exception tracebacks deliberately retained by independent tests')
report={'schema':'promotion_v13_provider_independent_fictional_enforcement_review_v1','source':{'path':str(SOURCE),'sha256':EXPECTED},'stream_source_sha256':hashlib.sha256(vr).hexdigest(),'fixture_sha256':hashlib.sha256(fixture_raw).hexdigest(),'check_count':len(checks),'checks':checks,'fixture_scope':'Independently authored private-core toy policy with seven maps and two one-part fictional wholes; uses pinned real stream verifier. Toy post code asserts actual reconstructed toy bytes. Public real-policy constructor is tested only for refusal. No claim of actual35d7 replay or production closure execution.','retained_exception_count':len(held_exceptions),'all_native_archive_part_payloads_unread':True,'actual_archive_decoded':False,'actual_capture_or_prepare_executed':False,'actual_final_budget_admitted':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode();(OUT/'tests.json').open('xb').write(b)
print(json.dumps({'check_count':len(checks),'tests_sha256':hashlib.sha256(b).hexdigest(),'selected_source_sha256':EXPECTED,'scope':'private-core owned fictional fixtures only'}))

