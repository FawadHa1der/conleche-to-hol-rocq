"""Finite independent metadata review; never import any operational module."""
import ast, copy, datetime, hashlib, json, math
from pathlib import Path

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud'); E=C/'evidence'
H=E/'persistent-string-promotion-v13-g7-mat9-peer-held-v1'; O=H/'independent-v1'
R=E/'persistent-string-promotion-v13-g7-mat9-resolved-source-v1'
G=E/'persistent-string-promotion-v13-g7-mat9-root-v1'
P=R/'independent-v1'; D=E/'persistent-string-promotion-boundary-selection-v11-draft'
checks=[]; negative=[]; observed={}
def sha(b): return hashlib.sha256(b).hexdigest()
def need(value,message):
    if not value: raise AssertionError(message)
    checks.append(message)
def strict(b):
    def pairs(rows):
        result={}
        for key,value in rows:
            if key in result: raise ValueError('duplicate JSON key')
            result[key]=value
        return result
    def bad(x): raise ValueError('nonfinite JSON')
    def floating(x):
        v=float(x)
        if not math.isfinite(v): bad(x)
        return v
    return json.loads(b,object_pairs_hook=pairs,parse_constant=bad,parse_float=floating)
def read(path,digest=None):
    with Path(path).open('rb') as f: b=f.read(16*2**20+1)
    need(len(b)<=16*2**20,'bounded metadata '+str(path))
    if digest: need(sha(b)==digest,'authenticated '+str(path))
    observed[str(path)]=sha(b)
    return b
def doc(path,digest=None): return strict(read(path,digest))
def desc(path): return {'path':str(path),'sha256':observed[str(path)]}
def literal(source,name):
    return ast.literal_eval(next(n.value for n in ast.parse(source).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets)))
def stamp(value):
    v=datetime.datetime.fromisoformat(value)
    need(v.tzinfo is not None and v.utcoffset()==datetime.timedelta(0),'UTC zero-offset timestamp')
    return v
def reject(label,call):
    try: call()
    except (AssertionError,ValueError,KeyError,TypeError): negative.append(label)
    else: raise AssertionError('accepted negative: '+label)

held_path=H/'independent-review.held.json'; assembly_path=H/'assembly.json'
held=doc(held_path,'87f814af40d7cfe94dc81173d97bccdc24c813fa3b1c80ede6dc0563f0415149')
assembly=doc(assembly_path,'65eeb4d0d5be5040eceed98c85b85a9ee069cb8d237a772c37b6403b9db352b6')
success=doc(H/'tool-return.json'); failure=doc(H/'attempt01-tool-return.json')
old_assembly=read(H/'assemble-held.py'); selected_assembly=read(H/'assemble-held-v2.py')
need(old_assembly.count(b"concrete['source']==SOURCE")==1 and selected_assembly==old_assembly.replace(b"concrete['source']==SOURCE",b"concrete['source']==dict(SOURCE,bytes=62250)"),'assembly exact one descriptor-shape correction')
need(failure['result']['chunk_id']=='2fbb0f' and failure['result']['exit_code']==1 and 'AssertionError: independent concrete actual source pass' in failure['result']['output'],'original failed assembly retained')
need(success['tool']=='exec_command' and success['result']['chunk_id']=='91f93b' and success['result']['exit_code']==0,'actual successful synchronous assembly return')
need(success['arguments']['workdir']==str(C.parent.parent) and success['arguments']['cmd']=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 verification/cloud/evidence/persistent-string-promotion-v13-g7-mat9-peer-held-v1/assemble-held-v2.py','exact assembly argv and workdir')
out=strict(success['result']['output'])
need(out['held']==dict(desc(held_path),bytes=8728) and out['assembly']==dict(desc(assembly_path),bytes=6039) and out['checks']==assembly['check_count']==41 and out['direct_count']==28 and out['full_port_complete'] is False,'assembly stdout joins held record and report')
target=C/'persistent-string-promotion-boundary-builder-independent-source-review-v9.json'
need(assembly['held_record']==dict(desc(held_path),bytes=8728) and assembly['proposed_canonical_record']=={'path':str(target),'sha256':observed[str(held_path)],'bytes':8728},'held content prediction is distinct from canonical placement')

expected_provenance={
 'concrete_source_and_placement_review':(P/'review.json','2a13f37f3f0b1683391b8aae375a2169aa30e6e99fcde7003817faa36bfb4a67'),
 'direct_map_proposal':(R/'review-map-proposal.json','490d8c6501782d0cd944ace8c12060643097f2b6081e8fb5933baffb459cc853'),
 'independent_direct_map_review':(P/'review-map-scope.json','4b76425373f8051a0dfa8b78066dbb0abfbe0fffe016a1e02f35a32ece8a980e'),
 'independent_source_manifest':(P/'source-manifest.json','6af8b56427e82bfa56cb83564385aed9474996cad2347163e351f7059f4e3c1b'),
 'independent_source_freeze':(P/'freeze.json','efd9a06b171fb713f6fc4e94cf363bef7b307d530b094d696e8ed7395e61edce'),
 'actual_source_generation':(G/'generation.json','5c459d6652ec3cf65eec16f7963643651f06a7ab7e56393821c71526e320a32e'),
 'actual_source_placement_tool_return':(G/'placement-tool-return.json','430db5c2dc61334a89568dc4ca4a1361ead00759db93db334ac7e1549dcbae8c')}
need(held['offline_source_review_provenance']=={k:{'path':str(p),'sha256':h} for k,(p,h) in expected_provenance.items()},'exact seven offline provenance descriptors')
docs={k:doc(p,h) for k,(p,h) in expected_provenance.items()}
source=held['source']; source_bytes=read(source['path'],'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c')
need(source=={'path':str(E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'),'sha256':sha(source_bytes)} and len(source_bytes)==62250,'actual MAT9 source descriptor')
roles=literal(source_bytes,'SOURCES'); direct=dict(roles.values()); direct[source['path']]=source['sha256']
need(len(roles)==27 and len(dict(roles.values()))==27 and len(direct)==28 and held['checked_files']==direct,'exact MAT9 plus 27 source descriptors')
need(str(target) not in direct and str(C/'persistent-string-promotion-boundary-builder-root-source-review-v9.json') not in direct and str(held_path) not in direct and all(str(p) not in direct for p,_ in expected_provenance.values()),'self, future MAT9 root, and seven offline leaves excluded from runtime map')
need(assembly['direct_count']==28 and assembly['provenance_count']==7 and assembly['source']==source,'assembly source and counts')
need(set(assembly['bounded_metadata_reads'])=={source['path'],*(str(p) for p,_ in expected_provenance.values())} and all(v['sha256']==observed[p] for p,v in assembly['bounded_metadata_reads'].items()),'assembly exact eight authenticated metadata inputs')

concrete=docs['concrete_source_and_placement_review']; scope=docs['independent_direct_map_review']; proposal=docs['direct_map_proposal']; manifest=docs['independent_source_manifest']; freeze=docs['independent_source_freeze']; gen=docs['actual_source_generation']; receipt=docs['actual_source_placement_tool_return']
need(concrete['source_derivation_and_placement_review_passed'] is True and concrete['blocking_findings']==[] and concrete['source']==dict(source,bytes=62250) and concrete['whole_actual_held_and_pure_source_equal'] is True and concrete['whole_pure_report_equal'] is True,'sealed concrete byte and receipt review joined')
need(scope['proposal_review_passed'] is True and scope['blocking_findings']==[] and scope['proposed_direct_peer_map']==direct and scope['root_count_if_fresh_observed_peer_added']==29 and scope['proposal']==held['offline_source_review_provenance']['direct_map_proposal'],'sealed finite map review joined')
need(proposal['proposal_checks_passed'] is True and proposal['proposed_peer_checked_files']==direct,'author proposed direct map agrees')
need(manifest['selected_source_review']==held['offline_source_review_provenance']['concrete_source_and_placement_review'] and manifest['finite_map_scope_review']==held['offline_source_review_provenance']['independent_direct_map_review'] and freeze['source_manifest']['sha256']==observed[str(P/'source-manifest.json')],'prior manifest and freeze bind exact reviewed records')
need(scope['complete_future_SC_or_phase_fit_established'] is False and scope['whole_nested_maps_replayed'] is False,'no wider selection or phase-fit claim inherited')
need(gen['actual_output']==dict(source,bytes=62250) and gen['six_source_descriptors_only'] is True,'actual source generation joins MAT9')
need(receipt['tool']=='exec_command' and receipt['result']['chunk_id']=='692c56' and receipt['result']['exit_code']==0,'actual synchronous MAT9 placement receipt')
placed=strict(receipt['result']['output'])
need(placed['actual_output']==gen['actual_output'] and placed['source_generation']==dict(held['offline_source_review_provenance']['actual_source_generation'],bytes=5310),'placement stdout joins source and generation')
need(stamp(gen['finished_utc'])<=stamp(held['recorded_utc']),'held review follows actual source placement')

old_peer=doc(C/'persistent-string-promotion-boundary-builder-independent-source-review-v8.json','675f88b5d2ac037796f7a66c71f60ed87938af566382ae47ef859f1f310686aa')
need(held['schema']==old_peer['schema']=='persistent_string_promotion_boundary_builder_independent_source_review_v8','existing semantic schema retained')
need(set(held)=={'assembly_author','blocking_findings','checked_files','compiler_launch_authorized','execution_authorization','full_port_complete','offline_source_review_provenance','proof_acceptance','recorded_utc','reviewer','runtime_admission','schema','scope','source','source_review_passed'},'closed held peer record domain')
need(held['reviewer']=='/root/control_actual_recovery/actual_verifier_peer' and held['assembly_author']=='/root/control_actual_recovery','reviewer and assembly author are separate explicit agents')
need(held['source_review_passed'] is True and held['blocking_findings']==[],'positive scoped source review and no blockers')
for record,label in [(held,'held'),(assembly,'assembly'),(concrete,'concrete'),(scope,'scope'),(gen,'generation')]:
    need(all(record[k] is False for k in ('execution_authorization','runtime_admission','proof_acceptance','full_port_complete')),label+' false authority flags')
need(held['compiler_launch_authorized'] is False and all(assembly[k] is False for k in ('canonical_record_written','root_authority_issued','actual_target_absence_observed','materializer_or_provider_executed')),'no compiler, runtime, canonical, or absence authority')
need(set(held['scope'])=={'canonical_records_placed_by_this_review','checked_map_role','complete_future_SC_or_phase_fit_established','materializer_or_provider_executed','nested_combined901_and_historical_contracts_unchanged','new_direct_map_is_not_old_audit_map_shape','offline_provenance_is_separate_from_checked_files','old15721_selection_and_complete_old_review_maps_must_remain','review'},'closed qualified scope domain')
need(all(held['scope'][k] is True for k in ('nested_combined901_and_historical_contracts_unchanged','new_direct_map_is_not_old_audit_map_shape','offline_provenance_is_separate_from_checked_files','old15721_selection_and_complete_old_review_maps_must_remain')) and all(held['scope'][k] is False for k in ('canonical_records_placed_by_this_review','complete_future_SC_or_phase_fit_established','materializer_or_provider_executed')),'historical conservation and source-only limits retained')

# Compile only two inert, extracted predicates. Their m.doc adapter reads held
# in-memory records, never files or a provider. The fictional root is not saved.
capture=read(E/'persistent-string-promotion-boundary-preparation-source-v10/prepare.py','78f0b3b4eb7cdfa012a45ffc15b0eb14be448e389ceaaf38d9f003f648748214')
builder=read(D/'capture-packet-source-v1/build.draft02.py','7b40531d5445c4c939c22c758629506cfa33a8642daa57c6db42ce89bcc7e4b3')
def inert(source_text,name,namespace):
    tree=ast.parse(source_text); node=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name==name)
    need(not any(isinstance(n,(ast.Import,ast.ImportFrom)) for n in ast.walk(node)),name+' extracted predicate has no imports')
    module=ast.Module(body=[node],type_ignores=[])
    exec(compile(module,'<isolated-inert-'+name+'>','exec'),namespace)
    return namespace[name]
def predicate_need(value,message):
    if not value: raise ValueError(message)
false_fields=literal(builder,'FALSE')
source_review=inert(capture,'source_review',{'need':predicate_need})
clearance=inert(builder,'clearance',{'need':predicate_need,'FALSE':false_fields})
peer_ref={'path':'/fictional/in-memory/peer.json','sha256':observed[str(held_path)]}
root_ref={'path':'/fictional/in-memory/root.json','sha256':'0'*64}
root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':dict(direct,**{peer_ref['path']:peer_ref['sha256']}),'independent_source_review':peer_ref,**{k:False for k in false_fields}}
class HeldMemory:
    def __init__(self,r,p): self.records={root_ref['path']:r,peer_ref['path']:p}; self.calls=[]
    def doc(self,ref):
        self.calls.append(dict(ref)); return self.records[ref['path']]
m=HeldMemory(root,held)
need(clearance(m,root_ref,peer_ref,source) is root and m.calls==[root_ref,peer_ref],'actual held peer fits isolated component predicate with in-memory fictional root')
source_review(root,{source['path']:source['sha256']},'in-memory fixture')
need(len(root['checked_files'])==29,'conditional root29 finite membership predicate positive')
for side in ('root','peer'):
    mutations=[('pass',lambda x:x.update(source_review_passed=False)),('blockers',lambda x:x.update(blocking_findings=['fictional'])),('source',lambda x:x['checked_files'].__setitem__(source['path'],'0'*64))]
    mutations += [(k,lambda x,k=k:x.__setitem__(k,True)) for k in false_fields]
    for label,mutation in mutations:
        r,p=copy.deepcopy(root),copy.deepcopy(held);mutation(r if side=='root' else p)
        reject(side+' '+label,lambda r=r,p=p:clearance(HeldMemory(r,p),root_ref,peer_ref,source))
r=copy.deepcopy(root);r['independent_source_review']={'path':'/fictional/wrong','sha256':'1'*64}
reject('wrong root peer join',lambda:clearance(HeldMemory(r,held),root_ref,peer_ref,source))
r=copy.deepcopy(root);r['issuer']='fictional-not-root'
reject('wrong root issuer',lambda:clearance(HeldMemory(r,held),root_ref,peer_ref,source))
for label,mutation in [('source omitted',lambda r:r['checked_files'].pop(source['path'])),('proof',lambda r:r.update(proof_acceptance=True)),('full',lambda r:r.update(full_port_complete=True))]:
    r=copy.deepcopy(root);mutation(r);reject('capture '+label,lambda r=r:source_review(r,{source['path']:source['sha256']},'fictional'))

result={'schema':'promotion_v13_g7_mat9_held_peer_independent_review_v1','reviewer':'/root/control_actual_recovery/actual_verifier_peer','candidate':desc(held_path),'candidate_bytes':8728,'assembly':desc(assembly_path),'source':source,'review_passed':True,'blocking_findings':[],
 'checked_files':{str(held_path):observed[str(held_path)]},'offline_audit_checked_files':dict(sorted((p,h) for p,h in observed.items() if p!=str(held_path))),
 'check_count':len(checks),'checks':checks,'negative_case_count':len(negative),'negative_cases':negative,
 'candidate_runtime_map_count':28,'offline_provenance_count':7,'root_count_conditional_on_distinct_observed_actual_peer':29,
 'consumer_predicate_scope':'Only isolated source_review and clearance AST functions, with held peer and fictional root in memory. No operational module imports or execution. No actual root record issued or canonical path inspected.',
 'previous_sealed_evidence_reused':True,'all28_leaf_sources_rescanned':False,'old15721_and_historical_maps_must_remain':True,'nested_combined901_contract_unchanged':True,'complete_future_SC_or_phase_fit_established':False,
 'future_canonical_peer':{'path':str(target),'sha256':None},'future_canonical_root':{'path':str(C/'persistent-string-promotion-boundary-builder-root-source-review-v9.json'),'sha256':None},
 'canonical_records_written':False,'actual_target_absence_observed':False,'operational_module_imported_or_executed':False,'selected_payloads_read_or_statted':False,'parent_freeze_cycle_avoided':True,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(result,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
with (O/'review.json').open('xb') as f:f.write(raw)
print(json.dumps({'review':{'path':str(O/'review.json'),'sha256':sha(raw),'bytes':len(raw)},'checks':len(checks),'negative_cases':len(negative),'metadata_pin_count':len(observed),'full_port_complete':False},sort_keys=True))
