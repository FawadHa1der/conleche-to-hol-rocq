"""Source/metadata-only lifetime audit; never calls a provider or operational role."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
HERE=Path(__file__).parent
PINS={
'persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py':'3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f',
'persistent-string-promotion-v13-downstream-summary-integration-source-v1/retained_summary.py':'4784802536acbf98ab0a3fce054a835c1252b68306ef322733dbf4a7ca08dc69',
'persistent-string-promotion-v13-downstream-summary-integration-source-v1/integration_fragments.py':'98e7307e50b11235c4c1f60459f13c85f519dc715ff362f4a6eecaec1b8dd51e',
'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py':'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71',
'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py':'016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277',
'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json':'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43',
'persistent-string-promotion-final-boundary-review-source-v6/review.py':'23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68',
'persistent-string-promotion-boundary-preparation-source-v8/prepare.py':'ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15',
'persistent-string-promotion-gate-materialization-source-v5/materialize.py':'de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77',
'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/review.json':'8d3792a97f7e356de2df81dd1814e3bd893bab46911cad99ee7f34fc19cb236c',
'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/ANALYSIS.md':'71391e49ef9adf5ca74f1bf16d2a5193132709b558310869d224c32d8a9cdfed',
}
raws={};checked={};checks=[];segments={}
def check(v,label):
 assert v,label
 checks.append(label)
for relative,h in PINS.items():
 p=E/relative;raw=p.read_bytes()
 check(hashlib.sha256(raw).hexdigest()==h,'exact source/metadata SHA '+relative)
 check(len(raw)<=16*2**20,'bounded source/metadata '+relative)
 raws[relative]=raw;checked[str(p)]=h
def source(suffix):return next(v.decode()for k,v in raws.items()if k.endswith(suffix))
def defs(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
builder=source('integration-source-v1/build.py')
helper=source('integration-source-v1/retained_summary.py')
fragments=source('integration-source-v1/integration_fragments.py')
mat=source('builder-source-v8/materialize_boundary.py')
summary=source('source-v1/summary_contract.py')
boundary=source('review-source-v6/review.py')
capture=source('preparation-source-v8/prepare.py')
writer=source('materialization-source-v5/materialize.py')
hd,fd,md,sd,bd,cd,wd=map(defs,(helper,fragments,mat,summary,boundary,capture,writer))
check("sources.update(summary_contract=SUMMARY_SOURCE, summary_policy=POLICY)"in builder,'boundary adds both summary sources to bootstrap SOURCES')
check("raws[str(path)]=raw"in bd['load_sources'],'bootstrap retains each source raw')
check("modules[name]=json.loads(raw)"in bd['load_sources'],'bootstrap retains parsed JSON policy')
check("modules[name]=scope"in bd['load_sources'],'bootstrap retains compiled summary namespace')
check("modules,h,checked,source_raw=load_sources()"in bd['main'],'boundary main holds raw source map')
check("for p,raw in source_raw.items():need(buffers[p]==raw"in bd['main'],'later physical capture is equality checked, not replaced by bootstrap bytes')
check("raw=buffers[path]"in hd['historical_summary_api']and"retained[path]=raw"in hd['historical_summary_api'],'retained loader aliases authenticated physical bytes')
check(hd['historical_summary_api'].count('exec(compile(')==1,'one fresh compiled namespace per helper call')
check(not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in ('read_bytes','read_text','stat','open','create_owner','make_provider','summary','accounting')for n in ast.walk(ast.parse(helper))),'retained helper has no filesystem/provider/export calls')
check("history_raw=encode(result['history']);result_raw=encode(result)"in fd['full_prepare'],'capture retains history and result encodings before summary validation')
check(fd['full_prepare'].index('returned=')<fd['full_prepare'].index('historical_summary_api'),'capture tuple is live during summary validation')
check("memory.buffers[p]is raw"in fd['full_prepare'],'capture preserves byte-object identity')
check("return result,history_raw,result_raw"in fd['full_prepare'],'capture returns encoded history/result, not Memory')
check("return prepared,checked,legacy,base"in fd['replay_preparation'],'boundary returns selected objects but no lifetime release')
check("memory._prepared_context = returned"in md['seal_prepared_context'],'Memory retains sealed seven-tuple cycle')
check("memory._representation_provider=representation_provider"in md['prepare'],'Memory owns single representation provider')
check(md['prepare'].index('history_ref=memory.add_history(history)')<md['prepare'].index("representation_provider=h['new_representation_provider'](inputs)"),'generated history precedes owner creation')
check("prepared_context=returned"in builder,'writer transform passes exact original tuple')
check("else:prepared_context=reuse_prepared_context(binding,buffers,prepared_context)"in md['materialize'],'supplied tuple follows reuse branch without prepare')
check("memory._prepared_context_binding is binding and memory._prepared_context_buffers is buffers"in md['reuse_prepared_context'],'reuse requires binding and buffer identities')
check(md['prepare'].count('representation_provider.finish_phase()')==1,'prepare finishes provider once')
check('validate_materialized_summary(materialized,pins,buffers)'in builder,'writer checks second-phase summary after materialize')
check(fd['compare_prepared'].count('historical_summary_api(')==1 and fd['validate_materialized_summary'].count('historical_summary_api(')==1,'writer invokes retained API twice sequentially')
check(fd['replay_preparation'].count('historical_summary_api(')==1 and fd['full_prepare'].count('historical_summary_api(')==1,'capture and boundary invoke retained API once each')
check(sd['compare_preparation_summaries'].count('_load_policy(')==1,'comparison parses fixed policy once for both summaries')
check(sd['_compare'].count('_validate(')==2,'comparison validates both witnesses against shared parsed policy')
check(sd['validate_summary'].count('_load_policy(')==1,'single-summary validation parses fixed policy once')
check('return json.loads(raw)'in sd['_load_policy'],'policy parsing allocates decoded metadata')
check("_sha(_canon(represented))"in sd['_coverage'],'coverage hashes a temporary canonical encoded map')
policy=json.loads(source('historical-representation-source-v1/fixed-policy-v4.json'))
rows=[]
for tag,spec in policy['G7']['map_contexts'].items():
 represented={p:policy['G7']['selected_logical_obligations'][p]['sha256']for p in spec['selected_paths']}
 rows.append({'tag':tag,'count':len(represented),'canonical_bytes':len(json.dumps(represented,sort_keys=True,separators=(',',':'),allow_nan=False).encode())})
for tag,spec in policy['whole_map_contexts'].items():
 rows.append({'tag':tag,'count':len(spec['represented_refs']),'canonical_bytes':len(json.dumps(spec['represented_refs'],sort_keys=True,separators=(',',':'),allow_nan=False).encode())})
check(len(rows)==9 and max(r['canonical_bytes']for r in rows)==274802,'exact fixed nine-map canonical temporary census')
policy_bytes=len(next(v for k,v in raws.items()if k.endswith('fixed-policy-v4.json')));summary_bytes=len(summary.encode())
check(policy_bytes==4072580 and summary_bytes==9980,'exact added summary/policy source byte lengths')
for label,mapping,names in [('retained_helper',hd,list(hd)),('integration',fd,list(fd)),('materializer',md,['prepare','materialize','seal_prepared_context','reuse_prepared_context']),('summary',sd,['_load_policy','_coverage','validate_summary','compare_preparation_summaries','_compare']),('boundary_baseline',bd,['load_sources','main']),('capture_baseline',cd,['main']),('writer_baseline',wd,['main'])]:
 segments[label]={name:mapping[name]for name in names}
old=json.loads(source('phase-buffer-budget-independent-v1/review.json'))
check(old['complete_final_phase_budget_proved']is False and old['hard_python_heap_or_RSS_bound_proved']is False,'earlier analysis grants no admission or heap proof')
report={
'schema':'promotion_v13_summary_raw_lifetime_source_subreview_v1','reviewer':'/root/phase_admission/raw_lifetimes','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'source_analysis_complete':True,
'scope':'Exact source/retained policy metadata only; no concrete role source generation, provider, payload capture, payload stat, current absence, acceptance or proof.',
'boundary_incremental_bootstrap_raw_bytes':policy_bytes+summary_bytes,'summary_policy_raw_bytes':policy_bytes,'summary_source_raw_bytes':summary_bytes,
'boundary_bootstrap_lifetime':'Inherited load_sources independently reads both additions into source_raw. main retains that map throughout full capture, prepare replay, reread and serialization; equality checks do not replace either byte object. Count 4,082,560 additional raw bytes beyond their captured physical counterparts.',
'retained_loader_raw_lifetime':'historical_summary_api holds references to buffers[path], with no explicit second source/policy byte allocation. Compiling and JSON decoding still allocate separate Python metadata.',
'helper_compile_calls_by_success_path':{'capture':1,'boundary':1,'writer':2},
'boundary_additional_bootstrap_compile_calls':1,
'helper_policy_parse_calls_by_success_path':{'capture':1,'boundary':1,'writer':2},
'boundary_additional_bootstrap_policy_parse_calls':1,
'namespace_lifetime':'Each exec creates a fresh function namespace; functions refer back to their globals. No cache, explicit clearing or cycle collection is present. Budget potentially retained namespaces; do not assume collection between writer calls.',
'parsed_policy_lifetime':'Each public summary API parses its fixed 4,072,580-byte policy again. Comparison shares one newly parsed policy for its two validations. Parsed dicts, decoded text, map-size dictionaries, sets and witness objects are Python heap allocations distinct from retained raw byte accounting.',
'coverage_canonical_encodings':rows,'maximum_single_coverage_raw_temporary_bytes':274802,
'coverage_temp_phase':'Successful summary helpers run after the relevant provider prepare/materialize has returned. Their canonical raw temporary is not automatically concurrent with the derived-whole replay. Charge it in the actual summary-validation phase; bootstrap raw duplicates remain live through replay.',
'capture_metadata_overlap':'full_prepare encodes returned history and result before summary validation while its sealed seven-tuple, Memory, provider, physical buffers and generated history remain live. Captured N/P excludes generated H; provider N/P includes H. Result/history encodings are distinct from retained generated history bytes.',
'context_reuse':'Writer transform passes prepared_context=returned; MAT8 authenticates and reuses the exact original tuple and byte-object anchors. No second prepare or owner is required on this branch. Snapshot/context cycles mean no implicit release can be assumed after capture or boundary replay.',
'unchanged_obligations':['Exact whole-stage bootstrap A_t accounting','Capture sorted chunk/join peak','Boundary journal splitlines and physical-capture serialization','Writer gate/materialization encodings and final full-journal hashing','Failure traceback and poisoned-provider retained reservations','Exact later U/K/R physical unions and actual metadata sizes','Existing RSS/headroom/time checks'],
'final_physical_selection_complete':False,'complete_phase_budget_admitted':False,'hard_python_heap_or_RSS_bound_proved':False,
'actual_operational_entrypoints_executed':False,'provider_called':False,'payload_opened_or_statted':False,
'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
for name,value in [('source-segments.json',segments),('review.json',report)]:
 with (HERE/name).open('x')as f:json.dump(value,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
own={str(HERE/name):hashlib.sha256((HERE/name).read_bytes()).hexdigest()for name in ('analyze.py','source-segments.json','review.json')}
manifest={'schema':'promotion_v13_summary_raw_lifetime_source_manifest_v1','files':dict(sorted({**checked,**own}.items())),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(HERE/'manifest.json').open('x')as f:json.dump(manifest,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'source_only':True,'review':{'path':str(HERE/'review.json'),'sha256':own[str(HERE/'review.json')]},'manifest_sha256':hashlib.sha256((HERE/'manifest.json').read_bytes()).hexdigest(),'boundary_added_raw_bytes':policy_bytes+summary_bytes,'summary_max_coverage_raw_bytes':274802,'complete_phase_budget_admitted':False,'full_port_complete':False},sort_keys=True))
