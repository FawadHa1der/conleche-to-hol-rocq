#!/usr/bin/env python3
"""Read-only review of the closed diagnostic session46293; never executes proof tools."""
import datetime, hashlib, json, math, os, pathlib, re, shlex, stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
O=E/'pool-copy0-v6-qed-factor-independent-actual-v1'
K=E/'pool-copy0-v6-qed-factor-root-controls-v1'
A=E/'pool-copy0-v6-qed-factor-diagnostic-actual-v1/20261211T042526-8bf992fbc4804cb88c17560d2691b173'
D=pathlib.Path('/workspace/.proof-native/pool-copy0-v6-qed-factor-diagnostic-v1')
B=pathlib.Path('/workspace/.proof-native/linux-persistent-string-promotion-v6')
S=E/'pool-copy0-v6-qed-factor-source-v1'
checked={}; identities={}; checks=[]
def ck(ok,label):
    if not ok: raise AssertionError(label)
    checks.append(label)
def ident(s):
    return {k:getattr(s,'st_'+k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
def read(p, expected=None, keep=True, limit=16*1024*1024):
    p=pathlib.Path(p); before=p.lstat(); ck(stat.S_ISREG(before.st_mode),'regular:'+str(p)); ck(before.st_size<=limit,'bounded:'+str(p))
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        ck(ident(before)==ident(os.fstat(fd)),'open identity:'+str(p))
        h=hashlib.sha256(); parts=[]
        while True:
            b=os.read(fd,1048576)
            if not b: break
            h.update(b)
            if keep: parts.append(b)
        ck(ident(before)==ident(os.fstat(fd))==ident(p.lstat()),'read identity:'+str(p))
    finally: os.close(fd)
    digest=h.hexdigest()
    if expected is not None: ck(type(expected) is str and digest==expected,'sha256:'+str(p))
    if str(p) in checked: ck(checked[str(p)]==digest,'repeat digest:'+str(p))
    checked[str(p)]=digest; identities[str(p)]=ident(before)
    return b''.join(parts) if keep else digest
def pairs(rows):
    o={}
    for k,v in rows:
        if k in o: raise ValueError('duplicate key')
        o[k]=v
    return o
def finite(o):
    if isinstance(o,float): ck(math.isfinite(o),'finite JSON number')
    elif isinstance(o,dict):
        for v in o.values(): finite(v)
    elif isinstance(o,list):
        for v in o: finite(v)
def parse(b):
    o=json.loads(b,object_pairs_hook=pairs,parse_constant=lambda s: (_ for _ in ()).throw(ValueError(s)));finite(o);return o
def js(p,h=None): return parse(read(p,h))
def desc(d):
    ck(set(d)=={'path','sha256'},'closed descriptor:'+str(d.get('path')))
    return js(d['path'],d['sha256'])
def dt(s): return datetime.datetime.fromisoformat(s.replace('Z','+00:00'))
def falseflags(o):
    for k in ('proof_acceptance','full_port_complete'): ck(o[k] is False,'false '+k)
def write(p,o):
    with pathlib.Path(p).open('x') as f: json.dump(o,f,sort_keys=True,indent=2);f.write('\n')

root_source=js(C/'pool-copy0-v6-qed-factor-root-source-and-copy-review-v1.json','8fae2b2eeb97c82e7dc1aa49a315b445cf7f425439b087a557b9a54b0b0344cc')
root_actual=js(C/'pool-copy0-v6-qed-factor-root-actual-review-v1.json','5054e57b7d5f890694327a2a89c922dbcf8df4189f5d3f6123c666e93a852b2c')
source_peer=desc(root_source['peer']); ck(source_peer['source_review_passed'] is True and source_peer['blocking_findings']==[],'source peer passed')
for p,h in source_peer['checked_files'].items(): read(p,h,keep=False)
candidate=read(S/'AguaLArenaPoolCopy0.v','809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617')
original=read(R/'rocq/AguaLArenaPoolCopy0.v','51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d')
read(B/'AguaLArenaPoolCopy0.v',hashlib.sha256(original).hexdigest())
cut=b'Proof.'; second=b'Theorem pool_copy0_literal_success'
ck(original.split(cut,1)[0]==candidate.split(cut,1)[0],'header/imports/first statement byte conserved')
ck(original[original.index(second):]==candidate[candidate.index(second):],'second theorem/proof/export byte conserved')
ck(not re.search(rb'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters)\b|(?:Unset|Set)\s+(?:Guard|Positivity)|(?:vm|native)_cast_no_check',candidate),'no textual admission or check bypass')
manifest=desc(root_source['copy_manifest']); manifestpath=root_source['copy_manifest']['path']
read(K/'retained-diagnostic-input-manifest.json',root_source['copy_manifest']['sha256'])
ck(manifest['copied_file_count']==587 and len(manifest['copied_files'])==587 and len(manifest['input_sha256'])==587,'closed587 manifest')
ck(manifest['candidate']==source_peer['candidate'] and manifest['independent_source_review']==root_source['peer'],'candidate source peer join')
preserved=desc(manifest['accepted_preservation_root']); peer=desc(preserved['independent_review']); archive=desc(manifest['whole_generation_manifest'])
ck(preserved['whole_generation_preserved'] is True and peer['whole_generation_preserved'] is True and peer['blocking_findings']==[],'accepted archive root/peer')
ck(preserved['preserved_by_sessions']==[20696] and preserved['failed_session']==70628,'accepted preservation sessions')
ck(preserved['whole_generation_manifest']==manifest['whole_generation_manifest']==peer['whole_generation_manifest'],'accepted manifest equality')
ck(archive['archive']==manifest['accepted_dependency_archive'],'accepted archive descriptor equality')
ivpath=E/'persistent-string-promotion-failure-v6/inventory-before.json'
iv=js(ivpath,archive['inventory_before_sha256']); after=js(ivpath.with_name('inventory-after.json'),archive['inventory_after_sha256'])
ck(iv==after and len(iv)==13343,'equal accepted archive inventories')
for p in (ivpath,ivpath.with_name('inventory-after.json'),pathlib.Path(manifest['whole_generation_manifest']['path'])): ck(peer['checked_files'][str(p)]==checked[str(p)],'archive peer checked join:'+str(p))
plan=js(C/'persistent-string-promotion-linux-dependencies-v6.json','6af111ba39961a98a347bcfaa86c7795d48ab4f3cbacdf95f9dd3e2e73d1b1f9')
deps=set()
def visit(m):
    for d in plan['modules'][m]['imports']:
        if d not in deps: deps.add(d); visit(d)
visit('AguaLArenaPoolCopy0'); ck(len(deps)==586 and 'AguaLArenaPoolCopy0' not in deps,'exact transitive dependency closure586')
expected_dest={str(D/(m+'.vo')) for m in deps}|{str(D/'AguaLArenaPoolCopy0.v')}
rows=manifest['copied_files']; ck({x['destination'] for x in rows}==expected_dest,'exact destination set')
ck({x['destination']:x['sha256'] for x in rows}==manifest['input_sha256'],'mapping/input equality')
ck(sum(x['bytes'] for x in rows)==manifest['copied_total_bytes']==22229604,'total copied bytes')
for row in rows:
    p=pathlib.Path(row['destination']); read(p,row['sha256'],keep=False)
    ck(identities[str(p)]==row['destination_identity'] and identities[str(p)]['size']==row['bytes'],'copy destination unchanged identity:'+p.name)
    ck(root_source['checked_files'][str(p)]==row['sha256']==root_source['checked_files'][row['source']],'root copy source/destination pins:'+p.name)
    if p.suffix=='.vo':
        archived=iv['generation/'+p.name]
        ck(row['source']==str(B/p.name)==archived['path'],'archive original path:'+p.name)
        ck(archived['kind']=='file' and archived['sha256']==row['sha256'] and archived['size']==row['bytes'],'archive digest/size:'+p.name)
        ck(row['source_identity']=={k:archived[k] for k in row['source_identity']},'archive original identity:'+p.name)
    else: ck(row['source']==str(S/p.name) and row['sha256']==source_peer['candidate']['sha256'],'candidate sole source replacement')

collection=js(K/'diagnostic-tool-terminal-collection.json','aad1c1d684ec2d126cb84cea3639917c3cbf74e52fa31fcfa5ef277152a2ffb9')
start=js(K/'diagnostic-start.json'); poll=js(K/'diagnostic-poll-001.json'); commandreq=js(K/'diagnostic-command-request.json')
ck(set(collection)=={'schema','recorded_utc','session_id','tool','arguments','tool_result','start','collections','direct_tool_terminal_collected','proof_acceptance','full_port_complete'},'closed11 collection')
ck(collection['session_id']==46293 and type(collection['session_id']) is int and collection['direct_tool_terminal_collected'] is True,'actual session and terminal flag')
ck(collection['start']==start and collection['collections']==[poll],'exact two raw calls')
ck(set(start)=={'tool','arguments','tool_result'} and start['tool']=='exec_command','start has exact original three fields, no invented timestamp')
ck(start['arguments']==commandreq['arguments'] and commandreq['tool']=='exec_command','request/start exact argv wrapper')
ck(start['tool_result']=={'chunk_id':'995fab','wall_time_seconds':1.000610284,'session_id':46293,'original_token_count':0,'output':''},'exact start raw return')
for k in ('tool','arguments','tool_result'): ck(collection[k]==poll[k],'top/last raw equality:'+k)
ck(poll['tool']=='write_stdin' and poll['arguments']=={'session_id':46293,'chars':'','yield_time_ms':1000,'max_output_tokens':2500},'exact terminal poll args')
tr=poll['tool_result'];ck(tr['chunk_id']=='02cbfa' and type(tr['exit_code']) is int and tr['exit_code']==0 and 'session_id' not in tr,'terminal exit0 no continuing session')
terminal=parse(tr['output']); ck(terminal=={'attempt':str(A),'status':'command_passed_not_proof_accepted','failure':None},'terminal stdout exact')
ck(commandreq['root_review']=={'path':str(C/'pool-copy0-v6-qed-factor-root-source-and-copy-review-v1.json'),'sha256':checked[str(C/'pool-copy0-v6-qed-factor-root-source-and-copy-review-v1.json')]} and commandreq['copy_manifest']==root_source['copy_manifest'],'request source/copy clearance join')
receipt=js(A/'receipt.json','45971252036f7b16b0a9c9a66a34e4124339fce56f3d455bfc6011ae2cfbdd6f')
ck(type(receipt['exit_code']) is int and receipt['exit_code']==0 and receipt['failure'] is None and receipt['status']==terminal['status'],'actual compiler success')
for name,h in receipt['evidence_files'].items(): read(A/name,h)
ck(set(receipt['evidence_files'])=={'request.json','admission.json','command.log','samples.jsonl','final-memory.json'},'closed successful raw evidence set')
request=js(A/'request.json'); admission=js(A/'admission.json'); finalmemory=js(A/'final-memory.json')
for k,v in request.items():
    if k not in {'exit_code','status'}: ck(receipt[k]==v,'receipt/request conserved:'+k)
ck(request['exit_code'] is None and request['status']=='not_started','request lifecycle')
expected_inputs=dict(manifest['input_sha256']);expected_inputs[manifestpath]=root_source['copy_manifest']['sha256']
ck(receipt['inputs']==expected_inputs and len(expected_inputs)==588,'exact588 input chain')
for p,h in receipt['inputs'].items(): ck(checked[p]==h,'receipt/post input join:'+p)
compiler='/workspace/.proof-native/opam/conleche-linux/bin/coqc'
argv=[compiler,'-q','-time','-R','.','ConLeche','AguaLArenaPoolCopy0.v']
ck(receipt['command']==commandreq['compiler_argv']==argv and receipt['cwd']==str(D),'exact compiler argv/cwd')
ck(receipt['executable']=={'path':compiler,'sha256':'c8012b0974b79d98519d585ea304be9b921a8491773fb234d2586d0bde24caf8'},'pinned compiler recorded')
ck(receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','pinned supervisor recorded');read(C/'linux_job.py',receipt['runner_sha256'])
tokens=shlex.split(start['arguments']['cmd']);split=tokens.index('--'); runner=tokens[:split]
ck(tokens[split+1:]==argv,'dispatch compiler args exact')
env={x.split('=',1)[0]:x.split('=',1)[1] for x in tokens[1:7]}
prefix='/workspace/.proof-native/opam/conleche-linux/lib/'
ck(tokens[0]=='env' and env=={'CAML_LD_LIBRARY_PATH':prefix+'stublibs','COQLIB':prefix+'coq','OCAMLLIB':prefix+'ocaml','OCAMLPATH':prefix[:-1],'ROCQLIB':prefix+'coq','ROCQRUNTIMELIB':prefix+'rocq-runtime'},'explicit six runtime environment bindings')
ck(runner[7:11]==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',str(C/'linux_job.py')],'existing isolated supervisor invocation')
opts=runner[11:];ck(len(opts)%2==0,'runner paired args'); pairslist=list(zip(opts[::2],opts[1::2]));inputlist=[v for k,v in pairslist if k=='--input'];other={k:v for k,v in pairslist if k!='--input'}
ck(len(inputlist)==588 and len(set(inputlist))==588 and set(inputlist)==set(expected_inputs),'dispatch exact588 inputs')
ck(other=={'--cwd':str(D),'--evidence':str(A.parent),'--timeout':'300','--rss-gib':'4','--reserve-gib':'7','--lock':'/workspace/.proof-linux/proof.lock','--output':str(D/'AguaLArenaPoolCopy0.vo')},'dispatch closed limits/path/output arguments')
policy=receipt['policy'];ck(policy['timeout_seconds']==300 and policy['rss_cap_bytes']==4*2**30 and policy['reserve_bytes']==7*2**30 and policy['sampling_seconds']==.1,'unchanged300/4/7/.1 policy')
ck(admission['effective_headroom_bytes']>=policy['rss_cap_bytes']+policy['reserve_bytes'],'admission threshold')
samples_bytes=read(A/'samples.jsonl');samples=[parse(x) for x in samples_bytes.splitlines()];ck(len(samples)==25,'25 actual samples')
rss=[sum(x['rss_bytes'] for x in row['members']) for row in samples];heads=[row['memory']['effective_headroom_bytes'] for row in samples]
ck(max(rss)==receipt['sampled_peak_group_rss_bytes']==472408064,'sampled RSS aggregate')
ck(min(heads)==receipt['minimum_headroom_bytes']==32183099392,'headroom aggregate')
ck(all(x<=policy['rss_cap_bytes'] for x in rss) and all(x>=policy['reserve_bytes'] for x in heads),'sample policy held')
ck(all(0<=x['elapsed_seconds']<receipt['elapsed_seconds'] for x in samples) and all(a['elapsed_seconds']<b['elapsed_seconds'] for a,b in zip(samples,samples[1:])),'sample monotonic elapsed chronology')
ck(receipt['elapsed_seconds']==2.692760077996354 and receipt['elapsed_seconds']<300,'recorded elapsed')
live=js(K/'live-control-observation.json','93e535c7cff89bb3e0b0a72a677b1064716d46ce88fcc7c6e180e859602ade02')
ck(live['attempt']==str(A) and live['sample_prefix_line']==samples[0] and live['sample_prefix_sha256']==hashlib.sha256(samples_bytes.splitlines(keepends=True)[0]).hexdigest(),'live first sample authenticated')
ancestry=live['recorded_worker_ancestry'];ck([x['pid'] for x in ancestry]==[142476,142473,142472,142471,142469,599],'recorded ancestry closed chain')
for i,row in enumerate(ancestry):
    raw=row['raw_stat'];pid=int(raw[:raw.index(' ')]);tail=raw[raw.rindex(')')+2:].split()
    ck((pid,tail[0],int(tail[1]),int(tail[2]),int(tail[19]))==(row['pid'],row['state'],row['ppid'],row['pgrp'],row['start_ticks']),'raw ancestry parse:'+str(pid))
    ck(row['ppid']==(ancestry[i+1]['pid'] if i+1<len(ancestry) else 0),'ancestry parent join:'+str(pid))
for row in samples:
    for member in row['members']: ck(all(member[k]==receipt['leader'][k] for k in ('pid','ppid','pgrp','start_ticks')),'sample worker identity')
ck(all(receipt['leader'][k]==ancestry[0][k] for k in ('pid','ppid','pgrp','start_ticks')),'receipt live leader join')
ck(dt(manifest['recorded_utc'])<=dt(root_source['recorded_utc'])<=dt(receipt['started_utc'])<=dt(admission['utc'])<=dt(live['recorded_utc'])<=dt(receipt['finished_utc'])<=dt(poll['recorded_utc'])<=dt(collection['recorded_utc']),'available enclosing chronology; no local start timestamp asserted')
ck(dt(receipt['started_utc'])<=dt(finalmemory['utc'])<=dt(receipt['finished_utc']),'final memory time enclosed')
log=read(A/'command.log','56ab1aecc83695defab6aefcc54cf22c2b4878ebf8da72bbf143f5d4741e5c11').decode()
qed=re.findall(r'Chars (\d+) - (\d+) \[Qed\.\] ([\d.]+) secs',log)
ck(qed==[('4596','4600','0.011'),('6177','6181','0.007')],'two Qed exact source ranges and times')
for a,b,t in qed: ck(candidate[int(a):int(b)]==b'Qed.','Qed range points to actual source')
ck(log.count('Closed under the global context')==2 and not re.search(r'(^|\n)(?:Axioms:|Error:|Warning:)',log),'two closed assumptions outputs without errors')
prints=re.findall(r'Closed under the global context\nChars (\d+) - (\d+) \[Print~Assumptions~[^\n]+',log)
ck(prints==[('6208','6270'),('6271','6336')],'assumption messages tied to exact command ranges')
ck([candidate[int(a):int(b)].decode() for a,b in prints]==['Print Assumptions AguaLArenaPoolCopy0.pool_copy0_body_success.','Print Assumptions AguaLArenaPoolCopy0.pool_copy0_literal_success.'],'assumptions refer to both original exports')
ck(set(receipt['outputs'])==set(receipt['expected_outputs'])=={str(D/'AguaLArenaPoolCopy0.vo')},'one declared target output')
output_names={'.AguaLArenaPoolCopy0.aux','AguaLArenaPoolCopy0.glob','AguaLArenaPoolCopy0.vo'}
ck({p.name for p in D.iterdir()}=={pathlib.Path(p).name for p in expected_inputs}|output_names,'diagnostic cwd exact inputs plus three outputs')
for p,d in root_actual['retained_outputs'].items():
    ck(pathlib.Path(p).name in output_names,'closed retained output name');read(p,d['sha256']);read(d['path'],d['sha256']);ck(identities[p]['size']==d['bytes']==identities[d['path']]['size'],'output retained byte counts')
ck(len(root_actual['retained_outputs'])==3 and checked[str(D/'AguaLArenaPoolCopy0.vo')]==receipt['outputs'][str(D/'AguaLArenaPoolCopy0.vo')],'actual output bound to receipt')
oldA=E/'pool-copy0-v6-timing-diagnostic-actual-v1/20261211T041115-cdeeb65229554cd7b25dcffd209623e2'
old=js(oldA/'receipt.json','7394d85f24acdefbed3025fa5fa153dfdbc6de8eed4b10989d7a7157b3a79834')
oldlog=read(oldA/'command.log','3a5daa0cfe11d84cf089b71a658e3aa2521ad977e92bc177ddc48b64a1fe29d0').decode()
ck(old['exit_code']==-15 and old['elapsed_seconds']==300.1148986480039 and old['policy']==receipt['policy'],'prior timeout same resource policy')
ck(old['command']==receipt['command'] and '[Qed.]' not in oldlog and oldlog.rstrip().endswith('0. secs (0.u,0.s)'),'prior unchanged diagnostic same compiler args first Qed incomplete')
oldinputs={pathlib.Path(p).name:h for p,h in old['inputs'].items() if p.endswith('.vo')};newinputs={pathlib.Path(p).name:h for p,h in receipt['inputs'].items() if p.endswith('.vo')};ck(oldinputs==newinputs and len(newinputs)==586,'prior and successful trials exact same586 dependency digests')
for o in (root_source,root_actual,source_peer,manifest,preserved,peer,archive,collection,commandreq,receipt,request,live): falseflags(o)
ck(root_actual['recursive_kernel_audit_performed'] is False and root_actual['whole694_endpoint_accepted'] is False,'root diagnostic scope only')
js(E/'pool-copy0-v6-qed-factor-supplemental-source-text-v1/observations.json','b2049c9f0082dcd15bc25b395e15b472623fd94208988a394c0ccdc03f5026b2')
read('/workspace/.proof-native/pool-copy0-v6-timing-diagnostic-v1/AguaLArenaPoolCopy0.v',hashlib.sha256(original).hexdigest())
for p,h in root_actual['checked_files'].items():
    if p not in checked:
        ck(pathlib.Path(p).is_relative_to(C) or pathlib.Path(p).is_relative_to(D) or p==str(B/'AguaLArenaPoolCopy0.v'),'finite corroborating root pin domain:'+p)
        read(p,h,keep=False)
ck(all(checked[p]==h for p,h in root_actual['checked_files'].items()),'all606 root actual pins independently read and matched')
summary={'schema':'pool_copy0_v6_qed_factor_independent_actual_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'review_passed':True,'checks_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'observed_identities':dict(sorted(identities.items())),'source':source_peer['candidate'],'source_peer':root_source['peer'],'actual_session':46293,'collection':root_actual['collection'],'receipt':root_actual['receipt'],'input_count':588,'copied_files':587,'dependency_objects':586,'output_count':3,'elapsed_seconds':receipt['elapsed_seconds'],'qed_seconds':[.011,.007],'closed_global_context_reports':2,'samples':25,'peak_sampled_group_rss_bytes':max(rss),'minimum_headroom_bytes':min(heads),'source_conservation_unchanged':True,'scope':'Independent finite reads and hashes of copied inputs, archive metadata joins, raw execution evidence and three outputs. Archive and executable binary were not re-executed or independently kernel audited. Original dependency payloads and archive bytes were not reread. Start wrapper has no local recorded_utc; only available enclosing chronology is asserted. The successful isolated diagnostic does not accept the full694 endpoint or any diagnostic object as origin.','proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False,'recursive_kernel_audit_performed':False,'whole694_endpoint_accepted':False,'current_absence_observed':False,'compiler_or_runner_executed_by_reviewer':False,'blocking_findings':[]}
write(O/'results.json',summary)
print(json.dumps({'review_passed':True,'checks':len(checks),'checked_files':len(checked),'results_sha256':hashlib.sha256((O/'results.json').read_bytes()).hexdigest()}))
