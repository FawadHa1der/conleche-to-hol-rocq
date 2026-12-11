"""Fictional final source-review role/hash/chronology checks only."""
import copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;source=H/'assemble.py';ns={'__name__':'final_clearance_fixtures','__file__':str(source)}
exec(compile(source.read_bytes(),str(source),'exec'),ns);anchors={k:{'path':str(p),'sha256':'a'*64}for k,p in ns['SUCCESSOR_PATHS'].items()};checks=[]
def review(name):
 d={'source_review_passed':True,'proof_acceptance':False,'full_port_complete':False,'blocking_findings':[],'checked_files':{v['path']:v['sha256']for v in anchors.values()},'recorded_utc':'2026-12-11T00:00:00+00:00'}
 if name.endswith('_root'):d.update(issuer='root',independent_source_review=anchors[name.removesuffix('_root')+'_peer'])
 else:d.update(reviewer='fictional_independent_reviewer')
 return d
for name in ('source_root','source_peer','materializer_root','materializer_peer'):
 ns['clearance_review'](name,review(name),anchors,'2026-12-11T01:00:00+00:00');checks.append('accept exact fictional '+name)
def reject(label,name,change):
 d=review(name);change(d)
 try:ns['clearance_review'](name,d,anchors,'2026-12-11T01:00:00+00:00')
 except (KeyError,ValueError):checks.append(label);return
 raise AssertionError(label)
reject('reject root identity substitution','materializer_root',lambda d:d.update(issuer='peer'))
reject('reject root pretending independent peer','materializer_peer',lambda d:d.update(reviewer='root'))
reject('reject unresolved blocking finding','materializer_peer',lambda d:d.update(blocking_findings=['blocked']))
reject('reject missing exact final materializer binding','materializer_root',lambda d:d['checked_files'].pop(anchors['materializer']['path']))
reject('reject wrong final materializer digest','materializer_peer',lambda d:d['checked_files'].update({anchors['materializer']['path']:'b'*64}))
reject('reject missing exact V11 guard','source_peer',lambda d:d['checked_files'].pop(anchors['guard']['path']))
reject('reject unrelated independent source review','source_root',lambda d:d.update(independent_source_review=anchors['materializer_peer']))
reject('reject source review after binding time','source_root',lambda d:d.update(recorded_utc='2026-12-11T02:00:00+00:00'))
reject('reject source review proof acceptance','materializer_root',lambda d:d.update(proof_acceptance=True))
d={'schema':'persistent_string_promotion_selection_v7_final_clearance_fictional_checks_v1','source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'checks':checks,'check_count':len(checks),'actual_metadata_or_payload_reads':False,'actual_binding_emitted':False,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False};p=H/'final-clearance-source-checks.draft.json';p.open('x').write(json.dumps(d,indent=2,sort_keys=True)+'\n');print(json.dumps({'checks':len(checks),'source_sha256':d['source_sha256'],'check_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
