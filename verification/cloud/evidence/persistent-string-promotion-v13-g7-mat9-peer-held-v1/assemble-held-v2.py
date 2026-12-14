"""Assemble a compact held review from prior actual independent source reviews."""
import ast,datetime,hashlib,json,math
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
R=E/'persistent-string-promotion-v13-g7-mat9-resolved-source-v1'
P=R/'independent-v1';G=E/'persistent-string-promotion-v13-g7-mat9-root-v1'
O=E/'persistent-string-promotion-v13-g7-mat9-peer-held-v1'
TARGET=C/'persistent-string-promotion-boundary-builder-independent-source-review-v9.json'
SOURCE={'path':str(E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'),'sha256':'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c'}
PROVENANCE={
 'concrete_source_and_placement_review':{'path':str(P/'review.json'),'sha256':'2a13f37f3f0b1683391b8aae375a2169aa30e6e99fcde7003817faa36bfb4a67'},
 'direct_map_proposal':{'path':str(R/'review-map-proposal.json'),'sha256':'490d8c6501782d0cd944ace8c12060643097f2b6081e8fb5933baffb459cc853'},
 'independent_direct_map_review':{'path':str(P/'review-map-scope.json'),'sha256':'4b76425373f8051a0dfa8b78066dbb0abfbe0fffe016a1e02f35a32ece8a980e'},
 'independent_source_manifest':{'path':str(P/'source-manifest.json'),'sha256':'6af8b56427e82bfa56cb83564385aed9474996cad2347163e351f7059f4e3c1b'},
 'independent_source_freeze':{'path':str(P/'freeze.json'),'sha256':'efd9a06b171fb713f6fc4e94cf363bef7b307d530b094d696e8ed7395e61edce'},
 'actual_source_generation':{'path':str(G/'generation.json'),'sha256':'5c459d6652ec3cf65eec16f7963643651f06a7ab7e56393821c71526e320a32e'},
 'actual_source_placement_tool_return':{'path':str(G/'placement-tool-return.json'),'sha256':'430db5c2dc61334a89568dc4ca4a1361ead00759db93db334ac7e1549dcbae8c'}}
checks=[];observed={}
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(ref):
 need(set(ref)=={'path','sha256'},'closed descriptor')
 with open(ref['path'],'rb')as f:b=f.read(16*2**20+1)
 need(len(b)<=16*2**20 and sha(b)==ref['sha256'],'bounded authenticated '+ref['path']);observed[ref['path']]={'sha256':sha(b),'bytes':len(b)};return b
def strict(b):
 def pairs(rows):
  d={}
  for k,v in rows:
   if k in d:raise ValueError('duplicate JSON key')
   d[k]=v
  return d
 def reject(x):raise ValueError('nonfinite JSON')
 def floating(x):
  v=float(x)
  if not math.isfinite(v):raise ValueError('nonfinite float')
  return v
 return json.loads(b,object_pairs_hook=pairs,parse_constant=reject,parse_float=floating)
docs={k:strict(raw(v))for k,v in PROVENANCE.items()}
source_raw=raw(SOURCE)
roles=ast.literal_eval(next(n.value for n in ast.parse(source_raw).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in n.targets)))
need(len(roles)==27 and len(dict(roles.values()))==27,'27 distinct source descriptors')
direct={SOURCE['path']:SOURCE['sha256'],**dict(roles.values())};need(len(direct)==28,'exact direct28')
concrete=docs['concrete_source_and_placement_review'];proposal=docs['direct_map_proposal'];scope=docs['independent_direct_map_review'];gen=docs['actual_source_generation'];receipt=docs['actual_source_placement_tool_return']
need(concrete['source_derivation_and_placement_review_passed']is True and concrete['blocking_findings']==[] and concrete['source']==dict(SOURCE,bytes=62250) and concrete['whole_actual_held_and_pure_source_equal']is True and concrete['whole_pure_report_equal']is True,'independent concrete actual source pass')
need(scope['proposal_review_passed']is True and scope['blocking_findings']==[] and scope['proposed_direct_peer_map']==direct and scope['candidate']==SOURCE,'independent exact direct map pass')
need(proposal['proposal_checks_passed']is True and proposal['proposed_peer_checked_files']==direct,'author proposal joins exact map')
need(scope['proposal']==PROVENANCE['direct_map_proposal'] and scope['root_count_if_fresh_observed_peer_added']==29,'independent proposal binding and next root count')
for record in (concrete,scope,gen):
 for k in ('execution_authorization','runtime_admission','proof_acceptance','full_port_complete'):need(record[k]is False,'false inherited '+k)
need(scope['complete_future_SC_or_phase_fit_established']is False and scope['whole_nested_maps_replayed']is False,'qualified scope retained')
need(gen['actual_output']==dict(SOURCE,bytes=62250) and gen['six_source_descriptors_only']is True,'actual root generation source join')
need(receipt['tool']=='exec_command' and receipt['result']['chunk_id']=='692c56' and receipt['result']['exit_code']==0,'actual synchronous root placement receipt')
stdout=strict(receipt['result']['output']);need(stdout['actual_output']==gen['actual_output'] and stdout['source_generation']==dict(PROVENANCE['actual_source_generation'],bytes=observed[PROVENANCE['actual_source_generation']['path']]['bytes']),'actual stdout joins source and generation')
need(docs['independent_source_freeze']['source_manifest']['sha256']==PROVENANCE['independent_source_manifest']['sha256'],'independent freeze joins manifest')
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
need(datetime.datetime.fromisoformat(gen['finished_utc'])<=datetime.datetime.fromisoformat(stamp),'review follows actual placement')
need(str(TARGET)not in direct and all(v['path']not in direct for v in PROVENANCE.values()),'self and new offline audit provenance excluded')
record={'schema':'persistent_string_promotion_boundary_builder_independent_source_review_v8',
 'reviewer':'/root/control_actual_recovery/actual_verifier_peer','assembly_author':'/root/control_actual_recovery','recorded_utc':stamp,
 'source_review_passed':True,'blocking_findings':[],'source':SOURCE,'checked_files':dict(sorted(direct.items())),
 'offline_source_review_provenance':PROVENANCE,
 'scope':{'review':'Actual MAT9 source bytes, exact six-role conservation, actual placement receipts, and finite direct source-review map membership.',
  'checked_map_role':'Exactly MAT9 plus its27 direct SOURCES descriptors. A distinct canonical MAT9 peer descriptor is added by the future root review to form29.',
  'old15721_selection_and_complete_old_review_maps_must_remain':True,'nested_combined901_and_historical_contracts_unchanged':True,
  'new_direct_map_is_not_old_audit_map_shape':True,'offline_provenance_is_separate_from_checked_files':True,
  'canonical_records_placed_by_this_review':False,'complete_future_SC_or_phase_fit_established':False,'materializer_or_provider_executed':False},
 'compiler_launch_authorized':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
O.mkdir(parents=True,exist_ok=True)
def write(name,b):
 p=O/name
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':sha(b),'bytes':len(b)}
held=write('independent-review.held.json',(json.dumps(record,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode())
report={'schema':'promotion_v13_g7_mat9_held_peer_record_assembly_v1','held_record':held,'proposed_canonical_record':{'path':str(TARGET),'sha256':held['sha256'],'bytes':held['bytes']},
 'source':SOURCE,'direct_count':28,'provenance_count':7,'checks':checks,'check_count':len(checks),'bounded_metadata_reads':observed,
 'canonical_record_written':False,'root_authority_issued':False,'actual_target_absence_observed':False,'materializer_or_provider_executed':False,
 'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
report_ref=write('assembly.json',(json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({'held':held,'assembly':report_ref,'checks':len(checks),'direct_count':28,'full_port_complete':False},sort_keys=True))
