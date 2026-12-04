#!/usr/bin/env python3
"""Instance-bound, read-only audit of the completed writer879 v4 run."""
from pathlib import Path
import datetime, hashlib, json, re, sys, tarfile, subprocess, fcntl

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
B = Path('/workspace/.proof-native/linux-push-writer-repair-v4')
PREFIX = Path('/workspace/.proof-native/opam/conleche-linux')
sys.path.insert(0, str(C))
def fail(*a, **k): raise RuntimeError('No processes or proof lock permitted during this audit')
subprocess.Popen = fail
fcntl.flock = fail
def sha(p):
    with Path(p).open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def need(x, why):
    if not x: raise ValueError(why)
def read(p):
    def pairs(items):
        d = {}
        for k,v in items:
            need(k not in d, 'duplicate JSON key'); d[k] = v
        return d
    return json.loads(Path(p).read_text(), object_pairs_hook=pairs)
need(sha(C/'rocq_extend.py') == 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa', 'driver anchor')
import rocq_extend as e
import rocq_dependencies as dep
e.linux_job.run = fail
inputs = {}
aliases = {}
def pin(p, expected=None):
    p = Path(p).absolute(); actual = sha(p)
    if expected is not None: need(actual == expected, 'hash: '+str(p))
    inputs[str(p)] = actual; aliases[str(p)] = str(p.resolve(strict=True))
    return actual
def archive(manifest, expected, build, current_controls=True):
    pin(manifest, expected); m = read(manifest)
    tar = next(manifest.parent.glob('*.tar.gz')); pin(tar,m['archive_sha256'])
    need(tar.stat().st_size == m['archive_bytes'], 'archive size')
    seen = set()
    with tarfile.open(tar) as stream:
        for member in stream:
            if member.isdir(): continue
            need(member.isfile(), 'nonregular archive entry')
            parts = Path(member.name).parts
            need('..' not in parts and not Path(member.name).is_absolute(), 'archive path')
            name = str(Path(*parts)); need(name not in seen, 'duplicate archive entry'); seen.add(name)
            row = m['files'][name]; payload = stream.extractfile(member).read()
            need(hashlib.sha256(payload).hexdigest() == row['sha256'] and len(payload) == row['size'], 'archive contents')
            pin(build/name, row['sha256'])
    need(seen == set(m['files']) and len(seen) == m['file_count'], 'archive membership')
    need({str(p.relative_to(build)) for p in build.rglob('*') if p.is_file()} == seen, 'live inventory differs')
    for source,row in m.get('control_sources',{}).items():
        if current_controls: pin(ROOT/source,row['sha256'])
        pin(manifest.parent/row['archived_as'],row['sha256'])
    return m

pin(C/'rocq_extend_partial_v3.py','0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417')
import rocq_extend_partial_v3 as v
manifest=C/'evidence/push-writer-repair-v4-kernel-pass-v1/archive-manifest.json'
m=archive(manifest,'448c30dfd91a78aa2de2a42a9b204c0f2ba982b5d5e321dc8b1709d2e4b0644d',B)
pin(B/'partial-extension-result.json','43b544cd301bbc6629d37b94683619ab585bf22e6d28d777166d86ca357d1ae7')
pin(B/'identity.json','850df289208273bb1c774602c38160c07ddf57d13ce416277cf699d089b5b124')
result=read(B/'partial-extension-result.json');identity=read(B/'identity.json');req=read(B/'request.json')
pin(B/'request.json',identity['request_sha256'])
contract=v.resource_contract()
need(all(req[k]==x for k,x in v.PROFILE.items()),'fixed resource arguments')
need(req['resource_contract']==identity['resource_contract']==result['resource_contract']==contract,'resource contracts')
need(req['source_root']==['/workspace/.proof-native/linux-generated'] and req['prefix']==str(PREFIX) and req['build']==str(B),'source/runtime roots')
plan_path=ROOT/req['plan'];pins_path=ROOT/req['source_pins'];plan=read(plan_path);pins=read(pins_path)
pin(plan_path,'22497f59626df97c1a188c9ace7a28ec4640a6f14b3275fe7c019378867a7742')
pin(pins_path,'735b459ba83e0fdbac933115285d9473ecfd45dfb772e0a3930bc5ac63c2196c')
need(read(B/'source-plan.json')==plan and read(B/'source-pins.json')==pins,'staged maps')
need(pins=={n:x['sha256'] for n,x in plan['modules'].items()},'complete pins')
need(dep.plan(plan['targets'],extra_roots=[Path(req['source_root'][0])])==plan,'independent source plan')
for n,x in plan['modules'].items():pin(ROOT/x['path'],x['sha256']);pin(B/(n+'.v'),x['sha256'])
scope_path=C/'push-writer-seven-target-source-scope-review-v1.json';pin(scope_path,'e13516d107912abb44e54ff701fa86b38aaa6fc466f5a2c852d122a2e53d9416');scope=read(scope_path)
need(plan['targets']==scope['exact_target_order'],'target scope order')
for n,row in scope['target_sources'].items():
    pin(ROOT/row['path'],row['sha256']);pin(ROOT/row['original_path'],row['original_sha256'])
    text=(ROOT/row['path']).read_text()
    for statement in row['public_declarations']:
        need(statement['statement'] in text,'public statement altered')
        need(hashlib.sha256(statement['statement'].encode()).hexdigest()==statement['sha256'],'statement digest')
for field in ('upstream_sources_rehashed','supporting_sources_rehashed'):
    for row in scope[field].values():pin(row['path'],row['sha256'])
for path,digest in scope['reviewed_files_sha256'].items():pin(ROOT/path,digest)
link_path=C/'push-writer-followon-resource-linkage-supplement-v3.json';pin(link_path,'beac5448600520b0b5946e152460ec8e3dfc7e95f007147b5dffff0cad2b8131')
for path,digest in read(link_path)['files_sha256'].items():pin(ROOT/path,digest)
print('Full 14,454-file archive/live inventory, 879-source map and 30 original declarations passed.',flush=True)
for path in PREFIX.rglob('*'):
    if path.is_file():aliases[str(path)]=str(path.resolve(strict=True))
origin=v.verify_origin(Path(req['partial_result']),req['partial_result_sha256'],PREFIX)
need(req['partial_result_sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3','actual partial583 anchor')
reused=e.select_reuse(origin['modules'],plan);need(len(reused)==583 and len(plan['order'])-len(reused)==296,'reuse counts')
index=read(B/'origin-index.json');pin(B/'origin-index.json',identity['origin_index_sha256'])
expected_index={'partial_certificate':origin['certificate'],'partial_certificate_sha256':origin['certificate_sha256'],'partial_preflight_sha256':origin['preflight_sha256'],'partial_kernel_receipt':origin['partial_kernel_receipt'],'original_build':origin['original_build'],'original_identity_sha256':origin['original_identity_sha256'],'metadata':index['metadata'],'origin_artifacts':origin['artifacts'],'all_origin_generations_must_remain_unchanged':True}
need(index==expected_index and set(index['metadata'])==set(origin['metadata']),'origin index reconstruction')
for path,row in index['metadata'].items():
    need(row['sha256']==origin['metadata'][path],'origin metadata hash');pin(path,row['sha256']);pin(row['snapshot'],row['sha256'])
for path,digest in origin['artifacts'].items():pin(path,digest)
expected_identity={'schema':'rocq_partial_extension_identity_v3','driver_sha256':v.SELF_SHA,'resource_contract':contract,'request_sha256':sha(B/'request.json'),'pinned_helpers':{**v.PINNED,**e.FROZEN},'plan_sha256':sha(plan_path),'source_pins_sha256':sha(pins_path),'partial_certificate_sha256':origin['certificate_sha256'],'partial_preflight_sha256':origin['preflight_sha256'],'original_identity_sha256':origin['original_identity_sha256'],'origin_index_sha256':sha(B/'origin-index.json'),'runtime':e.runtime_paths(PREFIX),'library_sha256':origin['library_sha256'],'tool_sha256':origin['tool_sha256'],'reused_modules':sorted(reused),'compile_modules':[n for n in plan['order'] if n not in reused],'proof_acceptance':False,'full_port_complete':False}
need(identity==expected_identity,'identity reconstruction')
controls=[B/name for name in ('identity.json','request.json','source-plan.json','source-pins.json','origin-index.json')]+[plan_path,pins_path,Path(origin['certificate']),Path(origin['build'])/'preflight.json',C/'rocq_extend_partial_v3.py',*[C/name for name in [*v.PINNED,*e.FROZEN]]]
controls=list(dict.fromkeys(p.resolve(strict=True) for p in controls));tools={n:PREFIX/'bin'/n for n in ('coqc','coqchk','coqdep','ocamlc')}
e.verify_dependency_receipts(plan,B,PREFIX,controls,origin['tool_sha256']);v.verify_dependency_policies(B)
v.verify_modules(plan,B,origin,reused,tools,controls)
order=read(B/'coqdep.json')['order'];command=[str(tools['coqchk']),'-silent','-o','-R','.','ConLeche']+['ConLeche.'+n for n in plan['targets']]
kernel=e.Evidence();kr,attempt=e.verify_receipt(result['kernel_receipt'],command,B,[B/(n+x) for n in order for x in ('.v','.vo')]+controls,[],origin['tool_sha256']['coqchk'],kernel)
v.verify_policy(kr,v.runner_policy(3600,4*2**30));summary=e.fresh.kernel_summary((attempt/'command.log').read_text());kernel.recheck()
need(result['status']=='partial_origin_extension_recursive_kernel_check_passed' and result['schema']=='rocq_partial_extension_result_v3' and result['targets']==plan['targets'] and result['source_modules']==879 and result['compiled_modules']==296 and result['reused_modules']==583 and result['recursive_kernel_checked'] is True and result['assumption_categories']==summary and result['identity_sha256']==sha(B/'identity.json') and result['proof_acceptance'] is False and result['full_port_complete'] is False,'result closure')
for key in ('driver_sha256','partial_certificate_sha256','partial_preflight_sha256','original_identity_sha256'):need(result[key]==identity[key],'result linkage '+key)
print('Partial583 ultimate compiler/copy/kernel lineage, all 296 new compiles and whole879 kernel verified.',flush=True)
expected_labels=['coqdep_sort','coqdep_adjacency']+['compile_'+n for n in order if n not in reused]+['recursive_kernel']
need([x['label'] for x in result['commands']]==expected_labels,'command execution order')
rows=[]
for row in result['commands']:
    p=Path(row['receipt']);pin(p,row['receipt_sha256']);r=read(p);label=row['label']
    if label.startswith('coqdep'):policy=v.runner_policy(120,2**30)
    elif label.startswith('compile_'):
        n=label[len('compile_'):];policy=v.compile_policy(n,plan['modules'][n]['sha256'])
        marker=read(B/'compiled'/(n+'.json'));need({k:row[k] for k in ('receipt','receipt_sha256')}=={k:marker[k] for k in ('receipt','receipt_sha256')},'command marker reference')
    else:policy=v.runner_policy(3600,4*2**30);need({k:row[k] for k in ('receipt','receipt_sha256')}==result['kernel_receipt'],'kernel command reference')
    need(r['policy']==policy,'actual expected resource policy');samples=[json.loads(x) for x in (p.parent/'samples.jsonl').read_text().splitlines()];admission=read(p.parent/'admission.json');final=read(p.parent/'final-memory.json')
    need(admission['effective_headroom_bytes']>=policy['rss_cap_bytes']+policy['reserve_bytes'],'admission bound')
    need(all(s['memory']['effective_headroom_bytes']>=policy['reserve_bytes'] and sum(x['rss_bytes'] for x in s['members'])<=policy['rss_cap_bytes'] for s in samples),'live resource bounds')
    need(max(sum(x['rss_bytes'] for x in s['members']) for s in samples)==r['sampled_peak_group_rss_bytes'],'sample peak summary')
    need(r['elapsed_seconds']<policy['timeout_seconds'],'timeout')
    before={x['path']:x['events'] for x in admission['cgroups']}
    for state in [*(s['memory'] for s in samples),final]:
        for cg in state['cgroups']:
            for key in ('oom','oom_kill','oom_group_kill'):need(cg['events'].get(key,0)==before[cg['path']].get(key,0),'OOM event changed')
    leader=r['leader'];proc=Path('/proc')/str(leader['pid'])/'stat'
    if proc.exists():need(proc.read_text().split(') ',1)[1].split()[19]!=str(leader['start_ticks']),'recorded command process still live')
    rows.append({'label':label,'receipt_sha256':sha(p),'policy':policy,'elapsed_seconds':r['elapsed_seconds'],'sampled_peak_group_rss_bytes':r['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':r['minimum_headroom_bytes']})
need(e.fresh.libraries(PREFIX)==identity['library_sha256'],'final complete runtime inventory')
for p,resolved in aliases.items():need(str(Path(p).resolve(strict=True))==resolved,'alias changed '+p)
for p,digest in inputs.items():need(sha(p)==digest,'input changed during audit '+p)
report={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'/root/obligation_audit','status':'actual_chain_and_seven_target_correspondence_review_passed','audit_script_sha256':sha(__file__),'result_sha256':sha(B/'partial-extension-result.json'),'identity_sha256':sha(B/'identity.json'),'request_sha256':sha(B/'request.json'),'archive_manifest_sha256':sha(manifest),'archive_sha256':m['archive_sha256'],'archive_files_checked':14454,'source_modules':879,'new_compiles':296,'verified_partial_origin_reuses':583,'original_public_declarations_unchanged':30,'original_target_proof_scripts':28,'library_files_checked':len(identity['library_sha256']),'aliases_stable':len(aliases),'commands':rows,'assumption_categories':summary,'reviewed_source_scope_sha256':sha(scope_path),'resource_linkage_supplement_sha256':sha(link_path),'target_sources':{n:{'sha256':plan['modules'][n]['sha256'],'object_sha256':sha(B/(n+'.vo')),'compile_receipt':{k:read(B/'compiled'/(n+'.json'))[k] for k in ('receipt','receipt_sha256')}} for n in plan['targets']},'inputs':inputs,'compiler_invoked_by_auditor':False,'kernel_invoked_by_auditor':False,'bounded_correspondence_accepted':True,'full_port_complete':False,'scope_by_module':scope['scope_by_module'],'remaining_boundaries':scope['important_boundaries'],'limits':['The successful child compile and independent recursive kernel evidence is authoritative; the outer process exit was not retained by root, and is not asserted.','No reuse of stopped-v2/v3 compiled modules; all 296 modules beyond the exact certified583 closure were compiled anew.','No fresh replay of the entire historical5684 closure or acceptance of the full port is claimed.','Old historical checkpoints and provisional follow-on source files remain unchanged.']}
out=C/'push-writer-actual-independent-review-v4.json';need(not out.exists(),'review already exists');out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'report':str(out),'sha256':sha(out),'status':report['status']}))

