"""Independent finite source/map review; no imported project definitions."""
import ast, hashlib, json, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
O=Path(__file__).parent; A=O.parent
checked={}; checks=[]; required={}; redirects={}
def need(value,label):
    assert value,label
    checks.append(label)
def read(path,sha):
    path=Path(path)
    need(path.is_relative_to(C) or str(path)==EXTERNAL,'finite source/metadata read location')
    b=path.read_bytes()
    need(len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==sha,'authenticated bounded source/metadata '+str(path))
    checked[str(path)]=sha
    return b
def doc(ref): return json.loads(read(ref['path'],ref['sha256']))
def literal_environment(source):
    values={}
    def literal(n):
        if isinstance(n,ast.Constant):return n.value
        if isinstance(n,ast.Name):return values[n.id]
        if isinstance(n,ast.Dict):return dict(zip(map(literal,n.keys),map(literal,n.values)))
        if isinstance(n,(ast.List,ast.Tuple)):return [literal(x) for x in n.elts]
        if isinstance(n,ast.Subscript):return literal(n.value)[literal(n.slice)]
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return -literal(n.operand)
        if isinstance(n,ast.BinOp) and isinstance(n.op,ast.Add):return literal(n.left)+literal(n.right)
        raise ValueError('outside literal declaration grammar')
    for n in ast.parse(source).body:
        if isinstance(n,ast.Assign):
            try:v=literal(n.value)
            except (ValueError,KeyError,TypeError):continue
            for target in n.targets:
                if isinstance(target,ast.Name):values[target.id]=v
    return values
EXTERNAL='/workspace/.proof-native/persistent-string-promotion-generation7-preservation-jobs-v1/20261211T071722-8c4d62c37e3444728f0df887fd12069a/receipt.json'
need(sys.flags.isolated and sys.dont_write_bytecode,'isolated no-bytecode source review')
report_ref={'path':str(A/'history-physical-audit.json'),'sha256':'55fb5bb36b26033f3adc0a21354270cc6f20cf9dba70d806cf009b876495dd0b'}
report=doc(report_ref)
author_source=read(A/'audit.py','e6fe78d1553256d52b56b4540e14c895e9904cfe443e8db75b858e7c321efa10')
ast.parse(author_source)
helper_ref={'path':str(E/'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py'),'sha256':'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'}
source=read(helper_ref['path'],helper_ref['sha256']).decode(); env=literal_environment(source)
tree=ast.parse(source); functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
def body(name):return ast.get_source_segment(source,functions[name])
policy_ref={'path':str(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'),'sha256':'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'}
policy=doc(policy_ref); binding=doc(report['binding']); pins=binding['input_refs']
need(len(pins)==15714,'exact failed SC cardinality')
replacement={(str(R/'rocq/AguaLArenaPoolCopy0Loop.v'),'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'):str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')}
for prefix in ['V11_POOL','V12_POOL','V13_PREPARATION']:
    replacement[env[prefix+'_CHECKED_SOURCE'],env[prefix+'_CHECKED_OLD']]=env[prefix+'_CHECKED_BEFORE']
route=body('v10_historical_checked_map')
need(route.count('inputs.raw(retained)')==4 and "inputs.raw({'path': path, 'sha256': sha})" in route,'four exact historical redirects and raw fallback')
for prefix in ['V11_POOL','V12_POOL','V13_PREPARATION']:
    need('path == '+prefix+'_CHECKED_SOURCE and sha == '+prefix+'_CHECKED_OLD' in route,'path-and-digest redirect '+prefix)
def add(ref,historical=False):
    p,h=ref['path'],ref['sha256'];q=replacement.get((p,h),p) if historical else p
    if p!=q:redirects[(p,h)]={'logical_path':p,'physical_path':q,'sha256':h}
    need(q not in required or required[q]==h,'compatible physical requirement '+q)
    required[q]=h
def meta(ref):add(ref);return doc(ref)
def merge(mapping):
    for p,h in mapping.items():add({'path':p,'sha256':h},True)
wrapper=body('v13_representation_checked_map')
need('provider.open_g7_map(operation_tag,source_ref,pins)' in wrapper and 'scope.file(path,sha)' in wrapper and 'v10_historical_checked_map(inputs,{path:sha},legacy,history)' in wrapper,'G7 represented/provider versus physical historical dispatch')
scopes=policy['G7']['map_contexts'];need(len(scopes)==7,'seven exact G7 contexts')
counts={}
for tag,scope in scopes.items():
    need(repr(tag) in source,'source declares context '+tag)
    m=meta(scope['source_record'])[scope['source_field']]
    selected=set(scope['selected_paths'])
    need(selected<=m.keys(),'represented scope subset '+tag)
    need(len(m)==scope['logical_map_entry_count'] and hashlib.sha256(json.dumps(m,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()==scope['logical_map_canonical_sha256'],'complete canonical scope identity '+tag)
    for p in selected:need(m[p]==policy['G7']['selected_logical_obligations'][p]['sha256'],'exact represented pin '+p)
    merge({p:h for p,h in m.items() if p not in selected})
    counts[tag]={'represented_count':len(selected),'complete_map_count':len(m),'physical_remainder_count':len(m)-len(selected),'source_record':scope['source_record'],'source_field':scope['source_field']}
need(counts==report['logical_G7_scope_counts'],'report exact G7 scope counts and authorities')
groups={'seven_G7_scoped_physical_remainders':len(required)}
prior=len(required)
direct=body('v12_direct_diagnostic')
for term in ["v10_historical_checked_map(inputs,root['checked_files'],legacy,history)","v10_historical_checked_map(inputs,receipt['inputs'],legacy,history)","v10_historical_checked_map(inputs,copy_root['checked_files'],legacy,history)","for value in (peer,actual,actual_peer)"]:
    need(term in direct,'source diagnostic demand '+term)
for sid in [42707,46293]:
    spec=env['V12_DIRECT_SPECS'][sid]
    need(next(j for j in binding['post_disposition_jobs'] if j['session_id']==sid)==spec['job'],'exact selected diagnostic '+str(sid))
    for name in ['collection','receipt','request','ancestry','copy_manifest','source_root','proposal','runner_source']:add(spec[name])
    root=doc(spec['source_root']);receipt=doc(spec['receipt']);merge(root['checked_files']);merge(receipt['inputs'])
    if sid==42707:
        copy_root=meta(spec['copy_root']);add(spec['copy_parameters']);add(root['copy_helper']);merge(copy_root['checked_files'])
        actual=meta(env['V12_TIMING_ROOT_ACTUAL']);merge(actual['checked_files'])
        for name,h in env['V12_TIMING_RAW_EVIDENCE'].items():add({'path':spec['attempt']+'/'+name,'sha256':h})
        raw_body=body('v12_direct42707_raw_closure')
        need("inputs.raw({'path':path,'sha256':sha})" in raw_body and 'v10_historical_checked_map(inputs,pins,legacy,history)' in raw_body,'42707 exact direct raw evidence plus root map')
    else:
        add(spec['previous_copy_manifest'])
        for ref in [root['peer'],spec['root_actual'],spec['peer_actual']]:merge(meta(ref)['checked_files'])
groups['two_direct_diagnostic_routes_additional']=len(required)-prior;prior=len(required)
for version,sid in [('V11',73700),('V12',70628),('V13',48634)]:
    need(any(j['session_id']==sid for j in binding['post_disposition_jobs']),'selected failed control job '+str(sid))
    fbody=body(version.lower()+'_failed_job_controls')
    for term in ["inputs.doc("+version+"_FAILED_CONTROL_HISTORY)","inputs.doc(history['prior_preflight'])","inputs.doc("+version+"_FAILURE_METADATA)"]:
        need(term in fbody,'source failed-control demand '+term)
    hist=meta(env[version+'_FAILED_CONTROL_HISTORY']);add(hist['prior_preflight']);add(env[version+'_FAILURE_METADATA'])
    if version=='V13':
        evidence=meta(env['V13_FAILED_RECEIPT_METADATA'])
        need("retained=inputs.doc(row['retained_receipt'])" in fbody,'each retained receipt physically read')
        for row in evidence['rows']:add(row['retained_receipt'])
for name in ['V13_PREFIX_HISTORY','V13_PREFIX_VECTORS','V13_PREFIX_STATUS','V12_PREFIX_HISTORY']:
    need('inputs.doc('+name+')' in body('v13_history_scope'),'source prefix demand '+name);add(env[name])
groups['failed_controls_and_prefix_additional']=len(required)-prior
need(groups==report['groups_additional_distinct'],'independent distinct groups match')
need(required==report['required_physical_refs'],'independent complete finite required map matches exactly')
need(len(required)==report['required_physical_ref_count']==report['selected_exact_count']==3621,'exact 3621 finite physical references')
for p,h in required.items():need(pins.get(p)==h,'exact selected pin '+p)
need(not report['missing'] and not report['conflicts'],'empty finite map missing/conflicting sets')
need(sorted(redirects.values(),key=lambda r:r['logical_path'])==sorted(report['explicit_historical_redirects'],key=lambda r:r['logical_path']),'exact actually encountered historical redirects')
need(not(set(policy['whole_representations'])&required.keys()),'neither represented whole HOL archive added physically')
need(set(report['physical_ref_reasons'])==set(required),'reason keys cover exact finite map')
need(len(report['checked_source_metadata'])==38,'author records 38 source/metadata reads')
for p,h in checked.items():
    if p!=report_ref['path']:need(report['checked_source_metadata'].get(p)==h,'peer-read source metadata agrees with author pin '+p)
for key in ['exhaustive_prepare_closure_proved','new_runtime_admission','proof_acceptance','full_port_complete','provider_prepare_or_consumer_executed','selected_nonmetadata_payloads_read_or_statted','failed_selection_modified']:
    need(report[key] is False,'author false scope/authority '+key)
need(len(report['unresolved_delegated_calls'])==6,'six unresolved delegated categories remain explicit')
own=Path(__file__).read_bytes();checked[str(Path(__file__))]=hashlib.sha256(own).hexdigest()
out={'schema':'promotion_v13_history_physical_demand_independent_source_review_v1','source_review_passed':True,'blocking_findings':[],'reviewed_report':report_ref,'checked_source_metadata':dict(sorted(checked.items())),'independent_check_count':len(checks),'independent_checks':checks,'exact_required_physical_ref_count':3621,'exact_selected_count':3621,'groups_additional_distinct':groups,'scope':'Independent source inspection and exact finite map reconstruction for seven G7 scopes, both direct diagnostics, failed controls and prefixes. No delegated definitions called.','source_citations':{name:{'path':helper_ref['path'],'sha256':helper_ref['sha256'],'start_line':functions[name].lineno,'end_line':functions[name].end_lineno}for name in ['v10_historical_checked_map','v13_representation_checked_map','v12_direct_diagnostic','v12_direct42707_raw_closure','v11_failed_job_controls','v12_failed_job_controls','v13_failed_job_controls','v13_history_scope']},'nonblocking_scope_omissions':['Diagnostics fixed(post) source and failed-control launch_start/original receipt refs are not separately enumerated by this author scan; parent identifies these as covered in the prior 1700-ref boundary scan. This review does not independently certify that separate scan and makes no new missing-physical claim.','Historical redirect provenance functions may impose extra metadata demands; this scan records destination raw refs only and explicitly leaves delegated provenance predicates unresolved.','The expected G7 input unions and retained receipt semantics are not recomputed from actual receipts here; complete policy-authority maps are authenticated as metadata only.','Author unused local excluded list does not enforce whole exclusion; independent review explicitly checks that both policy whole archive paths are absent from the required physical map.'], 'unresolved_delegated_calls':report['unresolved_delegated_calls'],'exhaustive_prepare_closure_proved':False,'provider_prepare_or_consumer_executed':False,'selected_nonmetadata_payloads_read_or_statted':False,'new_runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'history-audit-peer-review-v1.json';b=(json.dumps(out,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
with p.open('xb') as f:f.write(b)
print(json.dumps({'report':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)},'source_review_passed':True,'checks':len(checks),'checked_source_metadata':len(checked),'required_physical_refs':len(required),'blocking_findings':[],'full_port_complete':False},sort_keys=True))
