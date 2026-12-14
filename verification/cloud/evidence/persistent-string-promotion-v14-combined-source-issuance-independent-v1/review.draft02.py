"""Finite source issuance audit. Requires independently observed actual descriptors."""
import ast
import hashlib
import json
import os
import re
import stat
import sys
from datetime import datetime, timedelta
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
E=C/'evidence'
O=Path(__file__).parent
H=E/'persistent-string-promotion-v14-combined-peer-held-v1'
A=E/'persistent-string-promotion-v13-combined-map-sufficiency-source-audit-v1'
PEER=str(C/'persistent-string-promotion-recovery-independent-source-review-v14.json')
ROOT=str(C/'persistent-string-promotion-recovery-root-source-review-v14.json')
ROOT_FIELDS={'schema','issuer','recorded_utc','source_review_passed','blocking_findings','checked_files','independent_source_review','execution_authorization','proof_acceptance','full_port_complete'}
PEER_FIELDS={'schema','reviewer','recorded_utc','source_review_passed','blocking_findings','checked_files','scope','offline_source_review_provenance','execution_authorization','runtime_admission','proof_acceptance','full_port_complete'}
FIXED={
 'held_peer':(H/'combined-peer.held.json','84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010'),
 'inventory':(H/'source-hash-inventory.json','899fcf1c94d13b94b0682beba3b1c362020abe012bba698b15f1506386903ce4'),
 'source_return':(H/'source-review-tool-return.json','3e2dce9ab86a31b31bb47ba3fe102f82415f20fbcf941dd6230c3557195c4770'),
 'held_peer_review':(H/'independent-v1/review.json','d601c21b5238d668910afe43a1a530e64a6891e371cf4232852f724ab635902f'),
 'held_manifest':(H/'manifest.json','9b7b5e9bc4fc41fd665187d6bea4f468797d516cc4f43d5daf0c189512e9ce03'),
 'held_freeze':(H/'freeze.json','b092f213c4aa89747612f0063c1d3084d89e6f80189f8164c0908b941e541f02'),
 'map_audit':(A/'review.json','6766757f8285a1826653c50490bf70303af98db76796656009dc1b1a709648d4'),
 'component_recipe':(E/'persistent-string-promotion-v13-g7-coherent-route-source-v2/independent-v1/combined-runtime-component-recipe-v2.json','d51de2af17eb9a62bddbf4f1fafdf34000a73ba18f1d9bc03d8aac2acac17d4d'),
 'guard':(E/'run-persistent-string-promotion-guard-v14.py','d9288a54217e0493e74eff9fb9ee9c27ec4c5fa0d141c1913ac8476afaf8e68e'),
 'plan':(C/'persistent-string-promotion-launcher-candidate-v14.json','8365799324f6517e3495a0dd5edd6cea7bbd27a7ba22c31b77daf5fe976751f6'),
 'mat8':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
 'issuance_generation':(E/'persistent-string-promotion-v14-combined-source-root-v1/generation.json','a88af8205d026fecd69ca5acd4a5d1afbe5cc6e844c29070bdd180628f6af2a8'),
 'issuance_receipt':(E/'persistent-string-promotion-v14-combined-source-root-v1/issuance-tool-return.json','ddb1848555ecee2449e212e1c5002cd0f523cc66dec9fe7d00e704dd77ff4a3d'),
}
checks=[]
observed={}

def need(ok,label):
 if not ok:raise AssertionError(label)
 checks.append(label)

def sha(b):return hashlib.sha256(b).hexdigest()

def pairs(rows):
 d={}
 for k,v in rows:
  if k in d:raise ValueError('duplicate JSON key')
  d[k]=v
 return d

def parse(b):return json.loads(b,object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError(x)))

def encode(d):return(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()

def ref(d,expected_path=None):
 need(type(d)is dict and set(d)=={'path','sha256'},'closed source descriptor')
 need(type(d['path'])is str and type(d['sha256'])is str and re.fullmatch('[0-9a-f]{64}',d['sha256'])is not None,'source descriptor types')
 if expected_path is not None:need(d['path']==expected_path,'fixed observed canonical role '+expected_path)
 return d

def raw(p,h):
 p=Path(p)
 need(p.is_absolute()and p.is_relative_to(C)and '..'not in p.parts and p.suffix in {'.json','.py'},'finite source/metadata path '+str(p))
 for q in [p,*p.parents]:need(not stat.S_ISLNK(q.lstat().st_mode),'no source symlink '+str(q))
 s=p.lstat()
 need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*1024*1024,'bounded ordinary source/metadata '+str(p))
 with p.open('rb')as f:
  opened=os.fstat(f.fileno())
  need(stat.S_ISREG(opened.st_mode)and opened.st_nlink==1 and opened.st_size<=16*1024*1024,'bounded opened source/metadata '+str(p))
  b=f.read(16*1024*1024+1)
 need(len(b)<=16*1024*1024 and len(b)==s.st_size==opened.st_size and sha(b)==h,'exact bounded source/metadata bytes '+str(p))
 d={'sha256':h,'bytes':len(b)}
 need(str(p)not in observed or observed[str(p)]==d,'consistent finite source read '+str(p))
 observed[str(p)]=d
 return b

def byref(d):ref(d);return parse(raw(d['path'],d['sha256']))

def utc(value):
 need(type(value)is str and re.fullmatch(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,6})?(?:\+00:00|Z)',value)is not None,'explicit UTC source-review timestamp')
 d=datetime.fromisoformat(value.replace('Z','+00:00'))
 need(d.utcoffset()==timedelta(0),'zero UTC offset')
 return d

def assignment(b,name):
 nodes=[n.value for n in ast.parse(b).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets)]
 need(len(nodes)==1,'one literal assignment '+name)
 return nodes[0]

def cloudpath(b,name):
 n=assignment(b,name)
 need(isinstance(n,ast.BinOp)and isinstance(n.op,ast.Div)and isinstance(n.left,ast.Name)and n.left.id=='CLOUD'and isinstance(n.right,ast.Constant)and type(n.right.value)is str,'finite CLOUD path literal '+name)
 return str(C/n.right.value)

def body(b,name):
 text=b.decode();nodes=[n for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name==name]
 need(len(nodes)==1,'one conserved consumer '+name)
 return ast.get_source_segment(text,nodes[0]).encode()

def review(parameters):
 need(type(parameters)is dict and set(parameters)=={'schema','canonical_peer','canonical_root'},'closed actual observation parameters')
 need(parameters['schema']=='promotion_v14_combined_issuance_observed_inputs_v1','actual observation parameter schema')
 peer_ref=ref(parameters['canonical_peer'],PEER);root_ref=ref(parameters['canonical_root'],ROOT)
 # No canonical target is read until the independently supplied real descriptors pass.
 source={k:raw(p,h)for k,(p,h)in FIXED.items()}
 docs={k:parse(b)for k,b in source.items()if FIXED[k][0].suffix=='.json'}
 peer_bytes=raw(PEER,peer_ref['sha256']);root_bytes=raw(ROOT,root_ref['sha256'])
 need(peer_bytes==source['held_peer'],'canonical peer byte-for-byte equal selected held84dd')
 peer=parse(peer_bytes);root=parse(root_bytes)
 need(type(peer)is dict and set(peer)==PEER_FIELDS,'closed12 canonical peer')
 need(peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v13'and peer['source_review_passed']is True and peer['blocking_findings']==[],'canonical peer semantic source scope')
 need(type(root)is dict and set(root)==ROOT_FIELDS,'closed10 canonical root')
 need(root['schema']=='persistent_string_promotion_recovery_root_source_review_v13'and root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[],'canonical root semantic source scope')
 for k in ['execution_authorization','proof_acceptance','full_port_complete']:
  need(root[k]is False and peer[k]is False,'root/peer false '+k)
 need(peer['runtime_admission']is False,'peer runtime admission false')
 need(utc(peer['recorded_utc'])<=utc(root['recorded_utc']),'peer source-review event precedes root clearance event')
 need(root['independent_source_review']==peer_ref,'root joins independently observed canonical peer descriptor')
 known=docs['component_recipe']['component_resolved_content_pin_predictions']
 need(len(known)==900 and peer['checked_files']==known,'exact known900 peer map')
 need(PEER not in known and ROOT not in known,'no root or peer self map cycle')
 expected={**known,PEER:peer_ref['sha256']}
 need(type(root['checked_files'])is dict and len(expected)==len(root['checked_files'])==901 and root['checked_files']==expected,'exact root901 equals peer900 plus canonical peer')
 need(ROOT not in root['checked_files'],'root self path excluded')
 inventory=docs['inventory'];tool=docs['source_return'];stdout=parse(tool['output'])
 need(tool['chunk_id']=='966888'and tool['exit_code']==0,'preserved actual bounded source audit succeeded')
 need(stdout['held_peer']['sha256']==sha(peer_bytes)and stdout['source_inventory']=={'path':str(FIXED['inventory'][0]),'sha256':FIXED['inventory'][1]},'actual source audit receipt joins held peer and inventory')
 need(inventory['checked_file_count']==stdout['checked_files']==900 and inventory['checked_file_bytes']==stdout['source_bytes']==31172420,'exact preserved bounded source observation counts')
 need({p:d['sha256']for p,d in inventory['checked_files'].items()}==known,'inventory exact900 source hash map')
 need(sum(d['bytes']for d in inventory['checked_files'].values())==31172420,'inventory exact recorded source bytes')
 need(inventory['current_module_source_count']==stdout['current_modules']==694 and inventory['current_module_source_bytes_authenticated']is True,'preserved current694 source observation')
 need(docs['held_peer_review']['source_review_passed']is True and docs['held_peer_review']['blocking_findings']==[] and docs['held_peer_review']['selected_held_peer']['sha256']==sha(peer_bytes),'independent held peer review exact join')
 need(docs['held_freeze']['manifest']['sha256']==FIXED['held_manifest'][1]and docs['held_freeze']['held_canonical_peer']['sha256']==sha(peer_bytes),'held source seal exact joins')
 need(peer['offline_source_review_provenance']['bounded_source_hash_inventory']=={'path':str(FIXED['inventory'][0]),'sha256':FIXED['inventory'][1]},'offline source inventory explicit binding')
 need(len(peer['offline_source_review_provenance'])==16,'offline16 remains separate from active map')
 audit=docs['map_audit']
 need(audit['audit_passed']is True and audit['blocking_findings']==[] and audit['additional_pairs_required_in_new_combined_map_by_audited_readers']=={},'inherited complete concrete-reader membership audit')
 need(audit['old_root_extras']['count']==378 and audit['old_root_extras']['all_retained_in_old_SC']is True,'preserved declaration retains old378 extra source obligations')
 need([d['declared_count']for d in audit['separate_historical_closures']]==[30,61,986]and audit['separate_post_capture_root_counts']=={'post':41,'capture':45},'separate full historical authority maps retained')
 offline=audit['offline_five']['descriptors']
 need(type(offline)is dict and set(offline)=={'held_helper_root','helper','helper_freeze','helper_manifest','helper_peer'},'closed five offline provenance roles')
 for d in offline.values():
  ref(d)
  need(d['path']not in peer['checked_files'],'new repair provenance remains outside runtime map '+d['path'])
 guard=source['guard'];mat=source['mat8'];plan=docs['plan']
 need(cloudpath(guard,'V7_REVIEW')==ROOT and cloudpath(guard,'V7_PLAN')==str(FIXED['plan'][0]),'canonical guard root/plan selectors V14')
 need(ast.literal_eval(assignment(guard,'V7_PLAN_SHA'))==FIXED['plan'][1],'canonical guard exact actual plan hash')
 need(cloudpath(guard,'V7_OUTER')==str(E/'launch-persistent-string-promotion-actual-v14.py')and ast.literal_eval(assignment(guard,'V7_OUTER_SHA'))=='b61b1c16a8798b08b13b4a09b18a9213125b347bc7e9124016c651045303483f','canonical guard exact outer selector')
 helpers={str(C/(n+'.py')):h for n,h in ast.literal_eval(assignment(guard,'HELPERS')).items()}
 sources=ast.literal_eval(assignment(mat,'SOURCES'))
 need(sources['source_root'][0].endswith('-v13.json')and sources['source_peer'][0].endswith('-v13.json'),'MAT8 still selects historicalV13; compatibility is predicate-only')
 required_guard={**plan['source_inputs'],str(FIXED['plan'][0]):FIXED['plan'][1],str(FIXED['guard'][0]):FIXED['guard'][1],cloudpath(guard,'V7_OUTER'):ast.literal_eval(assignment(guard,'V7_OUTER_SHA')),PEER:peer_ref['sha256'],**helpers}
 required_mat_predicate={**required_guard,**{sources[n][0]:sources[n][1]for n in ['prepared_context','prepared_context_root','prepared_context_peer']}}
 need(len(required_guard)==898 and all(root['checked_files'].get(p)==h for p,h in required_guard.items()),'all concrete guard898 source obligations in root901')
 need(required_mat_predicate==root['checked_files'],'conserved MAT source_closure membership with future V14 descriptor retarget equals901')
 for name,b,digest in [('v7_source_authority',guard,'6b4bedb4b45f0b3d77cd65540d42e99e7f65a6be2301e10fbe1380306e4aa532'),('v7_bind_base_source_closure',guard,'bd440a93cfc1504ebad2ddf164ed8ed9344224441a59b465a9b0d36701199551'),('source_closure',mat,'82a58c08845ced4e141848fd54b0b9d2a1ec9500c94f752deb96f21beec983ea')]:need(sha(body(b,name))==digest,'exact conserved consumer body '+name)
 recipe=byref(plan['current_recipe']);modules=byref(recipe['plan']);pins=byref(recipe['pins'])
 current={str(R/row['path']):row['sha256']for row in modules['modules'].values()}
 need(len(current)==len(pins)==694 and all(row['sha256']==pins[n]for n,row in modules['modules'].items()),'current694 declared source module pins exact')
 need(all(root['checked_files'].get(p)==h and inventory['checked_files'][p]['sha256']==h for p,h in current.items()),'all current694 obligations in root map and preserved source inventory')
 generation=docs['issuance_generation'];receipt=docs['issuance_receipt']
 generation_fields={'MAT9_placed','blocking_findings','bounded_source_inventory','canonical_peer','canonical_root','checked_source_metadata','current_SC_capture_or_absence_claim','final_U_K_R_fit_established','full_port_complete','held_peer','independent_held_review','offline_provenance_in_runtime_map','old15721_selection_must_remain','old892_inputs_retained','operational_source_imported_or_executed','proof_acceptance','recorded_utc','review_check_count','runtime_admission','schema','source900_scan_repeated','source_metadata_bytes','source_metadata_file_count','source_review_passed'}
 need(type(generation)is dict and set(generation)==generation_fields and generation['schema']=='promotion_v14_combined_source_root_issuance_v1','closed actual issuance generation schema')
 actual_peer={**peer_ref,'bytes':len(peer_bytes)};actual_root={**root_ref,'bytes':len(root_bytes)}
 need(generation['canonical_peer']==actual_peer and generation['canonical_root']==actual_root,'independently hashed canonical files join actual issuance generation')
 need(generation['held_peer']=={'path':str(FIXED['held_peer'][0]),'sha256':FIXED['held_peer'][1]}and generation['bounded_source_inventory']=={'path':str(FIXED['inventory'][0]),'sha256':FIXED['inventory'][1]}and generation['independent_held_review']=={'path':str(FIXED['held_peer_review'][0]),'sha256':FIXED['held_peer_review'][1]},'actual generation exact held/inventory/independent joins')
 need(generation['source_review_passed']is True and generation['blocking_findings']==[] and generation['old15721_selection_must_remain']is True and generation['old892_inputs_retained']is True,'actual generation source-only preservation scope')
 for k in ['MAT9_placed','current_SC_capture_or_absence_claim','final_U_K_R_fit_established','full_port_complete','offline_provenance_in_runtime_map','operational_source_imported_or_executed','proof_acceptance','runtime_admission','source900_scan_repeated']:need(generation[k]is False,'actual generation false '+k)
 need(utc(generation['recorded_utc'])==utc(root['recorded_utc']),'actual generation/root source-clearance event exact')
 claimed=generation['checked_source_metadata']
 need(type(claimed)is dict and len(claimed)==generation['source_metadata_file_count']==52 and generation['source_metadata_bytes']==3057420,'actual issuance recorded finite metadata count')
 for p,d in claimed.items():
  need(type(p)is str and type(d)is dict and set(d)=={'sha256','bytes'}and type(d['bytes'])is int and 0<=d['bytes']<=16*1024*1024 and type(d['sha256'])is str and re.fullmatch('[0-9a-f]{64}',d['sha256'])is not None,'typed actual issuance metadata claim '+p)
  if p in observed:need(d==observed[p],'issuance metadata claim matches independently read source '+p)
 need(sum(d['bytes']for d in claimed.values())==3057420,'actual issuance recorded metadata bytes sum')
 need(type(receipt)is dict and set(receipt)=={'tool','arguments','result'}and receipt['tool']=='exec_command','complete actual issuance tool envelope')
 expected_args={'cmd':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 verification/cloud/evidence/persistent-string-promotion-v14-combined-source-root-v1/issue.py','workdir':str(R),'max_output_tokens':3000}
 need(receipt['arguments']==expected_args,'exact original issuance arguments without invented yield default')
 result=receipt['result']
 need(type(result)is dict and set(result)=={'chunk_id','exit_code','original_token_count','output','wall_time_seconds'}and result['chunk_id']=='995d40'and result['exit_code']==0 and type(result['output'])is str,'exact actual terminal issuance result')
 emitted=parse(result['output'])
 need(set(emitted)=={'canonical_peer','canonical_root','full_port_complete','generation','metadata_bytes','metadata_files','proof_acceptance','runtime_admission'},'closed actual issuance stdout')
 need(emitted['canonical_peer']==actual_peer and emitted['canonical_root']==actual_root and emitted['generation']=={'path':str(FIXED['issuance_generation'][0]),'sha256':FIXED['issuance_generation'][1],'bytes':len(source['issuance_generation'])},'actual stdout joins independently supplied and hashed canonical/generation descriptors')
 need(emitted['metadata_files']==52 and emitted['metadata_bytes']==3057420 and all(emitted[k]is False for k in ['proof_acceptance','runtime_admission','full_port_complete']),'actual stdout count/false scope')
 return {
  'schema':'promotion_v14_combined_source_issuance_independent_review_v1',
  'source_issuance_review_passed':True,'blocking_findings':[],
  'canonical_peer':{**peer_ref,'bytes':len(peer_bytes)},'canonical_root':{**root_ref,'bytes':len(root_bytes)},
  'peer_exact_held_bytes':True,'peer_checked_count':900,'root_checked_count':901,
  'root_schema_field_count':10,'peer_schema_field_count':12,
  'preserved_source_observation':{'tool_chunk':'966888','source_files':900,'source_bytes':31172420,'current_module_sources':694,'source_inventory':{'path':str(FIXED['inventory'][0]),'sha256':FIXED['inventory'][1]}},
  'physical_source_scan_repeated':False,'source_observation_is_new_current_identity_or_SC_authority':False,
  'consumer_compatibility':'Canonical guardV14 exact root/plan/outer selectors and conserved guard/MAT8 source predicates; MAT8 actual SOURCES remainV13. MAT9 finalization is not established.',
  'remaining_obligations':['Retain every old15721 SC pair, including old378 extras, then add every new actual required source/control pin.','Preserve full30/61/986 historical,41/45 post/capture, original583/577reuse117fresh, archive/representation and final-boundary root-map obligations.','Separate actual MAT9 source review, full U/count/bytes and phase-memory admission, current capture, identity, absence, gate chronology/freshness and proof/kernel acceptance remain required.'],
  'authenticated_source_metadata':observed,'check_count':len(checks),'checks':checks,
  'timestamp_scope':'Peer UTC is its source-review construction event, root UTC its clearance event; neither is asserted to be placement/receipt time. Inventory/tool966888 have no invented UTC.',
  'root_issuance_receipt_semantics_revalidated':True,
  'actual_issuance_generation':{'path':str(FIXED['issuance_generation'][0]),'sha256':FIXED['issuance_generation'][1]},
  'actual_issuance_receipt':{'path':str(FIXED['issuance_receipt'][0]),'sha256':FIXED['issuance_receipt'][1]},
  'root_recorded52_metadata_claims_all_reread':False,
  'receipt_scope':'Original995d40 terminal envelope/arguments/stdout joined to independently supplied canonical digests and immutable generation; root issue.py is not executed or independently replayed.',
  'canonical_writes_by_this_audit':False,'operational_sources_imported_or_executed':False,
  'MAT9_finalized_or_source_reviewed':False,'runtime_admission':False,
  'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
 }

if __name__=='__main__':
 if len(sys.argv)!=2:raise SystemExit('requires explicit actual parameters JSON path')
 p=Path(sys.argv[1]);need(p.is_relative_to(O)and p.suffix=='.json','own explicit parameters file')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and not stat.S_ISLNK(s.st_mode)and s.st_size<=16384,'bounded actual parameters')
 report=review(parse(p.read_bytes()))
 data=encode(report)
 with (O/'review.json').open('xb')as f:f.write(data)
 print(json.dumps({'source_issuance_review_passed':True,'review_sha256':sha(data),'checks':len(checks),'peer_checked_count':900,'root_checked_count':901,'canonical_writes':False,'physical900_scan_repeated':False,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
