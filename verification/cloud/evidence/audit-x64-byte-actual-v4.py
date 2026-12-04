#!/usr/bin/env python3
"""Instance-bound, read-only audit of the completed byte-decline v4 run."""
from pathlib import Path
import datetime, hashlib, json, re, sys, tarfile, subprocess, fcntl

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
B = Path('/workspace/.proof-native/linux-x64-decline-bytes-v4')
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
            need(parts[0] == build.name and '..' not in parts, 'archive path')
            name = str(Path(*parts[1:])); need(name not in seen, 'duplicate archive entry'); seen.add(name)
            row = m['files'][name]; payload = stream.extractfile(member).read()
            need(hashlib.sha256(payload).hexdigest() == row['sha256'] and len(payload) == row['bytes'], 'archive contents')
            pin(build/name, row['sha256'])
    need(seen == set(m['files']) and len(seen) == m['archive_member_files'], 'archive membership')
    need({str(p.relative_to(build)) for p in build.rglob('*') if p.is_file()} == seen, 'live inventory differs')
    for source,row in m.get('control_sources',{}).items():
        if current_controls: pin(ROOT/source,row['sha256'])
        pin(manifest.parent/row['archived_as'],row['sha256'])
    return m

launch_path=C/'x64-decline-byte-root-reuse-plan-v4.json'
pin(launch_path,'3ff16d6fec9d7055015b5b1006f716544d342d7808c66bf69240e55512ed4166')
launch=read(launch_path); req=read(B/'request.json'); pin(B/'request.json')
argv=launch['command_argv']; need(argv[:2] == ['python3','verification/cloud/rocq_extend.py'], 'launch executable')
expected={}; numeric={'compile_rss_gib','compile_seconds','audit_rss_gib','audit_seconds','reserve_gib'}
for j in range(2,len(argv),2):
    k=argv[j].removeprefix('--').replace('-','_');need(k not in expected,'duplicate launch option')
    expected[k]=float(argv[j+1]) if k in numeric else argv[j+1]
expected['source_root']=[];need(req == expected, 'outer request not equal reviewed launch')
need((req['compile_rss_gib'],req['compile_seconds'],req['audit_rss_gib'],req['audit_seconds'],req['reserve_gib']) == (2,300,2,1800,7),'resource anchor')
manifest=C/'evidence/x64-decline-byte-kernel-pass-v4/archive-manifest.json'
m=archive(manifest,'941b01227807529ae98d10118b634c2feb97c290c0309dda2ea9c71fe433bf6a',B)
result=read(B/'extension-result.json'); identity=read(B/'identity.json')
pin(B/'extension-result.json','2b36c46e564d8b13da3dbb26708e8e81d7162331dbf9d1bc443b15d89a0cbd50')
pin(B/'identity.json','ec619fb963c9504d1f47219cdb18339f1163fbd0238e9ba42a5c0c6d01b2e91a')
plan_path=ROOT/req['plan'];pins_path=ROOT/req['source_pins'];plan=read(plan_path);pins=read(pins_path)
pin(plan_path,identity['plan_sha256']);pin(pins_path,identity['source_pins_sha256'])
need(read(B/'source-plan.json')==plan and read(B/'source-pins.json')==pins,'staged maps')
need(pins=={n:v['sha256'] for n,v in plan['modules'].items()},'complete pins')
need(dep.plan(plan['targets'])==plan,'independent provisional plan')
for n,v in plan['modules'].items(): pin(ROOT/v['path'],v['sha256']);pin(B/(n+'.v'),v['sha256'])
print('Archive, external launch/request anchor and complete source map passed.',flush=True)
for path in PREFIX.rglob('*'):
    if path.is_file(): aliases[str(path)] = str(path.resolve(strict=True))
origin=e.verify_origin(Path(req['origin_kernel_result']),req['origin_kernel_result_sha256'],PREFIX,req['origin_identity_sha256'])
reused=e.select_reuse(origin['modules'],plan)
need(len(reused)==6 and set(plan['modules'])-reused=={'X64DeclineBytes'},'reuse set')
index=read(B/'origin-index.json');pin(B/'origin-index.json',identity['origin_index_sha256'])
need(index['kernel_result']==origin['kernel_result'] and index['kernel_result_sha256']==origin['kernel_result_sha256'] and index['origin_identity_sha256']==origin['identity_sha256'] and index['origin_artifacts']==origin['artifacts'] and index['origin_build_must_remain_unchanged'] is True,'origin index')
need(set(index['metadata'])==set(origin['metadata']),'origin metadata set')
for path,row in index['metadata'].items():
    need(row['sha256']==origin['metadata'][path],'origin snapshot digest');pin(path,row['sha256']);pin(row['snapshot'],row['sha256'])
for path,digest in origin['artifacts'].items(): pin(path,digest)
expected_identity={'kind':'rocq_extension_v1','driver_sha256':e.SELF_SHA,'frozen_helpers':e.FROZEN,'plan_sha256':sha(plan_path),'source_pins_sha256':sha(pins_path),'origin_kernel_result_sha256':origin['kernel_result_sha256'],'origin_identity_sha256':origin['identity_sha256'],'origin_index_sha256':sha(B/'origin-index.json'),'runtime':e.runtime_paths(PREFIX),'library_sha256':origin['identity']['library_sha256'],'tool_sha256':origin['identity']['tool_sha256'],'reused_modules':sorted(reused),'compile_modules':[n for n in plan['order'] if n not in reused],'proof_acceptance':False,'full_port_complete':False}
need(identity==expected_identity,'identity reconstruction')
controls=[B/n for n in ('identity.json','source-plan.json','source-pins.json','origin-index.json')]+[plan_path,pins_path,Path(origin['kernel_result']),Path(origin['build'])/'identity.json',C/'rocq_extend.py',*[C/n for n in e.FROZEN]]
controls=list(dict.fromkeys(p.resolve(strict=True) for p in controls));tools={n:PREFIX/'bin'/n for n in ('coqc','coqchk','coqdep','ocamlc')}
e.verify_dependency_receipts(plan,B,PREFIX,controls,identity['tool_sha256'])
e.verify_modules(plan,B,origin,reused,tools,identity['tool_sha256'],controls)
kernel=e.Evidence();command=[str(tools['coqchk']),'-silent','-o','-R','.','ConLeche','ConLeche.X64DeclineBytes']
kr,attempt=e.verify_receipt(result['kernel_receipt'],command,B,[B/(n+x) for n in plan['order'] for x in ('.v','.vo')]+controls,[],identity['tool_sha256']['coqchk'],kernel)
summary=e.fresh.kernel_summary((attempt/'command.log').read_text());kernel.recheck()
need(result['status']=='extension_recursive_kernel_check_passed' and result['targets']==plan['targets'] and result['source_modules']==7 and result['compiled_modules']==1 and result['reused_modules']==6 and result['recursive_kernel_checked'] is True and result['assumption_categories']==summary and result['identity_sha256']==sha(B/'identity.json') and result['proof_acceptance'] is False and result['full_port_complete'] is False,'result acceptance structure')
rows=[]
need([r['label'] for r in result['commands']]==['coqdep_sort','coqdep_adjacency','compile_X64DeclineBytes','recursive_kernel'],'command labels')
for row in result['commands']:
    p=Path(row['receipt']);pin(p,row['receipt_sha256']);r=read(p);label=row['label'];seconds,rss=(120,2**30) if label.startswith('coqdep') else ((300,2*2**30) if label.startswith('compile') else (1800,2*2**30))
    policy={'timeout_seconds':seconds,'rss_cap_bytes':rss,'reserve_bytes':7*2**30,'sampling_seconds':0.1,'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap','warning':'sampling is not an allocation reservation or hard cgroup limit'}
    need(r['policy']==policy,'actual resource policy');samples=[json.loads(x) for x in (p.parent/'samples.jsonl').read_text().splitlines()];admission=read(p.parent/'admission.json');final=read(p.parent/'final-memory.json')
    need(admission['effective_headroom_bytes']>=rss+7*2**30,'admission threshold')
    need(all(s['memory']['effective_headroom_bytes']>=7*2**30 and sum(x['rss_bytes'] for x in s['members'])<=rss for s in samples),'recorded live bounds')
    need(max(sum(x['rss_bytes'] for x in s['members']) for s in samples)==r['sampled_peak_group_rss_bytes'],'sample RSS summary')
    need(r['elapsed_seconds']<seconds,'elapsed cap')
    before={x['path']:x['events'] for x in admission['cgroups']}
    for state in [*(s['memory'] for s in samples),final]:
        for cg in state['cgroups']:
            for key in ('oom','oom_kill','oom_group_kill'):need(cg['events'].get(key,0)==before[cg['path']].get(key,0),'OOM events changed')
    leader=r['leader'];proc=Path('/proc')/str(leader['pid'])/'stat'
    if proc.exists():need(proc.read_text().split(') ',1)[1].split()[19]!=str(leader['start_ticks']),'recorded process still live')
    rows.append({'label':label,'receipt_sha256':sha(p),'policy':policy,'elapsed_seconds':r['elapsed_seconds'],'sampled_peak_group_rss_bytes':r['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':r['minimum_headroom_bytes']})
lineage=read(C/'x64-decline-byte-attempt-lineage-v1.json');pin(C/'x64-decline-byte-attempt-lineage-v1.json','1887906b1b086b38df1509bde5051ddebbff1e8331ec09c05288db192aa86870')
statements=[]
for a in lineage['attempts']:
    p=ROOT/a['source'];pin(p,a['source_sha256']);text=p.read_text();statements.append(re.findall(r'(?m)^(?:Theorem|Lemma)\s+.*?(?=\nProof\.)',text,re.S))
    pin(ROOT/a['root_plan'],a['root_plan_sha256']);pin(a['compile_receipt'],a['compile_receipt_sha256'])
    if a['attempt']<4:archive(ROOT/a['archive_manifest'],a['archive_manifest_sha256'],Path(a['compile_receipt']).parents[2],current_controls=False)
need(all(s==statements[0] for s in statements) and len(statements[0])==22,'22 original statements')
for p,d in lineage['review_chain'].items():pin(ROOT/p,d)
pin(ROOT/'rocq/X64DeclineBytes.v','2561ecbd08e81e07dbec2340d597db168d078917297345e9adbcfd87f0db399e')
need(e.fresh.libraries(PREFIX)==identity['library_sha256'],'final runtime inventory')
for p,resolved in aliases.items():need(str(Path(p).resolve(strict=True))==resolved,'alias changed '+p)
for p,d in inputs.items():need(sha(p)==d,'input changed during audit '+p)
report={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'/root/obligation_audit','status':'actual_chain_and_bounded_correspondence_review_passed','audit_script_sha256':sha(__file__),'source_target_sha256':sha(ROOT/'rocq/X64DeclineBytes.v'),'object_sha256':sha(B/'X64DeclineBytes.vo'),'result_sha256':sha(B/'extension-result.json'),'identity_sha256':sha(B/'identity.json'),'outer_request_sha256':sha(B/'request.json'),'external_launch_plan_sha256':sha(launch_path),'archive_manifest_sha256':sha(manifest),'archive_files_checked':485,'source_modules':7,'new_compiles':1,'verified_origin_reuses':6,'original_theorem_statements_unchanged':22,'origin_module_count':len(origin['modules']),'library_files_checked':len(identity['library_sha256']),'aliases_stable':len(aliases),'commands':rows,'assumption_categories':summary,'inputs':inputs,'compiler_invoked_by_auditor':False,'kernel_invoked_by_auditor':False,'bounded_correspondence_accepted':True,'full_port_complete':False,'scope':'Exact actual 140-byte ELF slice, the bounded five-form decoder and six modeled instructions establish the small-region decline in the existing Rocq scalar semantics under no-wrap PIE image placement, small R9 and loaded caller return word. All original theorem statements remain unchanged.','limitations':['No verified ELF extraction/loader, hardware ISA refinement, native process execution, full checker acceptance path or full-port completion.','Code is an immutable image separate from data memory; unified code/data memory refinement is a later obligation.','Historical origin compiler resource policies are retained evidence, not retroactively subject to new v4 caps.','d68 outer request has no built-in identity binding: this audit independently anchors its exact bytes through the reviewed launch plan and frozen successful archive.']}
out=C/'x64-decline-byte-actual-independent-review-v4.json';need(not out.exists(),'review already exists');out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'report':str(out),'sha256':sha(out),'status':report['status']}))
