"""Additive independent source delta and owned clearance fixtures; no selection execution."""
import ast,copy,datetime,hashlib,json
from pathlib import Path
H=Path(__file__).parent;A=H.parent;checked={};checks=[]
def raw(p,h=None):
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(p,d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ck(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
old=raw(A/'assemble.before-final-clearance.py','b3f7c8c1fdfa26159c0d2fa407c35f7b57961a10fcc43828b2dc223cb0dcb9a0').decode()
new=raw(A/'assemble.py','edcc2d55b4da9f6410df5090c048c9517a3124e741c62964a4746dba52dc3616').decode()
prior=doc(H/'working-source-review.json','f544dd77eded2de141557f446d0ee6d3a0cc80400df5e8cdbf8df820a7f441e2');doc(H/'working-source-tool-collection.json')
ck(prior['working_source_review_passed']is True and prior['check_count']==45 and prior['final_source_review_passed']is False,'prior45-check working review retained as historical metadata')
ot,nt=ast.parse(old),ast.parse(new);of={n.name:n for n in ot.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};nf={n.name:n for n in nt.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
ck(set(nf)==set(of)|{'clearance_review'},'sole new definition clearance_review')
ck(all(ast.get_source_segment(old,n)==ast.get_source_segment(new,nf[k])for k,n in of.items()if k!='build'),'all prior classes/helpers unchanged byte-for-byte')
before="a=config['successor_anchors'][name];review=s.doc(a['path'],a['sha256'],'final reviewed source clearance chronology');need(review['source_review_passed']is True and review['proof_acceptance']is False and review['full_port_complete']is False,'final source clearance');need(datetime.datetime.fromisoformat(review['recorded_utc'])<=datetime.datetime.fromisoformat(now),'binding after final source review')"
after="a=config['successor_anchors'][name];review=s.doc(a['path'],a['sha256'],'final reviewed source clearance chronology');clearance_review(name,review,config['successor_anchors'],now)"
ob=ast.get_source_segment(old,of['build']);nb=ast.get_source_segment(new,nf['build']);ck(ob.count(before)==1 and ob.replace(before,after)==nb,'build has only exact final-clearance call substitution')
old_other=[n for n in ot.body if not isinstance(n,(ast.FunctionDef,ast.ClassDef))];new_other=[n for n in nt.body if not isinstance(n,(ast.FunctionDef,ast.ClassDef))]
ck([ast.dump(n)for n in old_other]==[ast.dump(n)for n in new_other],'all imports/constants/main-guard unchanged')
author=doc(A/'final-clearance-source-checks.draft.json');raw(A/'test_final_clearance.py')
ck(author['source_sha256']==checked[str(A/'assemble.py')]and author['check_count']==13,'same source13 author clearance checks inspected')
ns={'datetime':datetime}
nodes=[nf['need'],nf['clearance_review']];exec(compile(ast.Module(body=nodes,type_ignores=[]),'<independent pure clearance predicate>','exec'),ns)
validate=ns['clearance_review'];stamp='2026-12-11T02:00:00+00:00';future='2026-12-11T03:00:00+00:00'
names=('plan','guard','outer','helper','source_migration','materializer','source_root','source_peer','materializer_root','materializer_peer')
anchors={n:{'path':'/owned-fixture/'+n,'sha256':hashlib.sha256(n.encode()).hexdigest()}for n in names}
def fixture(name):
 d={'source_review_passed':True,'proof_acceptance':False,'full_port_complete':False,'blocking_findings':[],'checked_files':{v['path']:v['sha256']for v in anchors.values()},'recorded_utc':'2026-12-11T01:00:00+00:00'}
 if name.endswith('_root'):d.update(issuer='root',independent_source_review=anchors[name.removesuffix('_root')+'_peer'])
 else:d.update(reviewer='independent_peer')
 return d
for name in ('source_root','source_peer','materializer_root','materializer_peer'):
 validate(name,fixture(name),anchors,stamp);checks.append('accept exact clear '+name)
def reject(label,name,change):
 d=fixture(name);change(d)
 try:validate(name,d,anchors,stamp)
 except (ValueError,KeyError,TypeError):checks.append('reject '+label)
 else:raise AssertionError('bad clearance admitted '+label)
reject('false source pass','source_root',lambda d:d.update(source_review_passed=False))
reject('truthy nonboolean source pass','source_root',lambda d:d.update(source_review_passed=1))
reject('proof acceptance','materializer_peer',lambda d:d.update(proof_acceptance=True))
reject('full completion','source_peer',lambda d:d.update(full_port_complete=True))
reject('blocking finding','materializer_root',lambda d:d.update(blocking_findings=['blocked']))
reject('checked map absent','source_root',lambda d:d.update(checked_files=None))
reject('wrong root issuer','source_root',lambda d:d.update(issuer='peer'))
reject('wrong peer anchor','materializer_root',lambda d:d.update(independent_source_review=anchors['source_peer']))
reject('root masquerading as independent','source_peer',lambda d:d.update(reviewer='root'))
reject('blank independent reviewer','materializer_peer',lambda d:d.update(reviewer='  '))
reject('future clearance timestamp','materializer_root',lambda d:d.update(recorded_utc=future))
for key in ('plan','guard','outer','helper','source_migration'):
 reject('source review omits '+key,'source_peer',lambda d,key=key:d['checked_files'].pop(anchors[key]['path']))
reject('materializer review wrong source digest','materializer_peer',lambda d:d['checked_files'].update({anchors['materializer']['path']:'0'*64}))
raw(Path(__file__))
result={'schema':'persistent_string_promotion_selection_v7_independent_clearance_delta_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'working_source_review_passed':True,'final_source_review_passed':False,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_files':checked,'previous_working_review':{'path':str(H/'working-source-review.json'),'sha256':checked[str(H/'working-source-review.json')]},'historical_before_source':{'path':str(A/'assemble.before-final-clearance.py'),'sha256':checked[str(A/'assemble.before-final-clearance.py')]},'current_source':{'path':str(A/'assemble.py'),'sha256':checked[str(A/'assemble.py')]},'historical_review_checked_maps_not_replayed_as_current_inputs':True,'scope':'Only new final-clearance predicate and exact build call substitution reviewed; all prior selection/closure/census/conservation code unchanged. Owned fictional dictionaries only. Complete final source configuration, concrete materializer reviews and final selected binding remain separate pending review.','actual_build_called':False,'physical_leaf_census_performed':False,'actual_prepare_executed':False,'selected_payload_contents_read':False,'final_binding_accepted':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'clearance-delta-review.json';b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();p.open('xb').write(b)
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'final_source_review_passed':False,'full_port_complete':False},sort_keys=True))
