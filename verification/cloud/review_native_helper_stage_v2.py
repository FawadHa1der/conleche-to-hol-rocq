#!/usr/bin/env python3
"""Read-only audit of a completed independent helper SOURCE staging job.

This is not a helper-build audit. It never invokes Lake, clones, compilers,
generators or the shared lock. Current default audit replay uses read-only Git.
"""
import sys
sys.dont_write_bytecode=True
import argparse
import hashlib
import math
import os
from pathlib import Path
import stat
import tomllib
import types

PATH=Path(__file__).with_name('native_helper_stage_contract_v1.py')
CONTRACT_SHA='84559942a3000d2c50d71c43147222d889b50e62601bfd291e2a104b894d7575'
raw=PATH.read_bytes()
if hashlib.sha256(raw).hexdigest()!=CONTRACT_SHA:raise RuntimeError('reviewed helper staging contract changed')
c=types.ModuleType('helper_staging_contract_auditor');c.__file__=str(PATH)
exec(compile(raw,str(PATH),'exec'),c.__dict__)

def read(path):return c.r.protocol.strict_json(Path(path).read_bytes())

def read_bound(path,digest):return c.r.protocol.strict_json(c.r.read_verified(path,digest))

def completed_runner_gate(receipt):
    c.MEMORY.completed_receipt_gate(receipt)
    c.require(not any(key in receipt for key in ('stop_action','emergency_stop','cleanup_failure')), 'runner stop/cleanup contradiction')

def _signature(value):
    return [value.st_dev,value.st_ino,value.st_mode,value.st_nlink,value.st_size,value.st_mtime_ns,value.st_ctime_ns]

def _safe(path):
    """Filesystem-only terminal helper; never calls a provenance callback."""
    path=Path(path)
    if not path.is_absolute() or str(path)!=os.path.normpath(str(path)):
        raise ValueError('terminal noncanonical path')
    for ancestor in [*reversed(path.parents),path]:
        if ancestor.is_symlink():raise ValueError('terminal symlinked path: '+str(ancestor))
    return path

def _regular(path,expected=None):
    path=_safe(path);before=path.lstat()
    if not stat.S_ISREG(before.st_mode):raise ValueError('terminal nonregular file')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),'rb') as stream:
        if _signature(os.fstat(stream.fileno()))!=_signature(before):raise ValueError('terminal file descriptor identity changed')
        digest=hashlib.file_digest(stream,'sha256').hexdigest()
        if _signature(os.fstat(stream.fileno()))!=_signature(before):raise ValueError('terminal file changed during hash')
    if _signature(path.lstat())!=_signature(before):raise ValueError('terminal file path changed during hash')
    if expected is not None and digest!=expected:raise ValueError('terminal anchored bytes differ: '+str(path))
    return {'kind':'file','stat':_signature(before),'sha256':digest}

def _tree(root,allow_links=False):
    """Exact membership, identities and bytes, including empty directories."""
    root=_safe(root);rows={}
    def visit(directory):
        before=directory.lstat()
        if not stat.S_ISDIR(before.st_mode):raise ValueError('terminal directory replaced')
        relative=str(directory.relative_to(root));rows[relative]={'kind':'directory','stat':_signature(before)}
        with os.scandir(directory) as stream:entries=sorted(list(stream),key=lambda row:row.name)
        for entry in entries:
            path=directory/entry.name;value=path.lstat();key=str(path.relative_to(root))
            if stat.S_ISLNK(value.st_mode):
                if not allow_links:raise ValueError('terminal unexpected tree symlink')
                target=os.readlink(path);resolved=path.resolve(strict=True)
                if not resolved.is_relative_to(root):raise ValueError('terminal tool symlink escapes prefix')
                if _signature(path.lstat())!=_signature(value):raise ValueError('terminal symlink identity changed')
                rows[key]={'kind':'symlink','stat':_signature(value),'target':target,'resolved':str(resolved)}
            elif stat.S_ISDIR(value.st_mode):visit(path)
            elif stat.S_ISREG(value.st_mode):rows[key]=_regular(path)
            else:raise ValueError('terminal unexpected special file')
        if _signature(directory.lstat())!=_signature(before):raise ValueError('terminal directory changed during inventory')
        with os.scandir(directory) as stream:after=sorted(entry.name for entry in stream)
        if after!=[entry.name for entry in entries]:raise ValueError('terminal directory membership changed during inventory')
    visit(root)
    return rows

def _mapping_digest(value):
    return hashlib.sha256(__import__('json').dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def add_anchor(files,path,digest):
    path=str(c.r.absolute(str(path)));c.r.protocol.digest(digest)
    if path in files and files[path]!=digest:raise ValueError('contradictory dependency anchor: '+path)
    files[path]=digest

def derive_default_contracts(plan,review):
    """Pure derivation from authenticated frozen plan/source-review buffers."""
    contracts={}
    for phase in ('conleche','conagua'):
        rows=[row for row in plan['phases'] if row['phase']==phase]
        checked=[row for row in review['phases'] if row['phase']==phase]
        if len(rows)!=1 or len(checked)!=1:raise ValueError('missing/duplicate default phase contract')
        argv=rows[0]['command_argv'];separator=argv.index('--');outer=argv[3:separator];options={}
        if len(outer)%2:raise ValueError('malformed frozen default argv')
        for index in range(0,len(outer),2):
            name=outer[index]
            if name not in {'--cwd','--evidence','--timeout','--rss-gib','--reserve-gib','--lock','--input','--output'}:
                raise ValueError('noncanonical frozen default option')
            if name not in ('--input','--output') and name in options:raise ValueError('duplicate default singleton')
            options.setdefault(name,[]).append(outer[index+1])
        inputs={}
        for path,digest in checked[0]['command_inputs_sha256'].items():add_anchor(inputs,Path(path).resolve(strict=True),digest)
        if set(inputs)!={str(Path(p).resolve(strict=True)) for p in options['--input']}:
            raise ValueError('frozen plan/source review input contract differs')
        child=argv[separator+1:];output=Path(child[child.index('--output')+1])
        if set(options['--output'])!={str(output/'phase.json'),str(output/'artifacts.json')}:
            raise ValueError('frozen default output contract differs')
        contracts[phase]={'command':child,'cwd':options['--cwd'][0],'evidence':options['--evidence'][0],
                          'inputs':inputs,'outputs':options['--output'],'output_directory':str(output)}
    return contracts

def default_control_contracts():
    # These three files are read by the actual default auditors but are not all
    # present in their original worker command input maps. Bind them explicitly.
    pins={'native-core-build-plan-v1.json':c.MEMORY.PLAN_SHA,
          'native-core-worker-independent-review-v1.json':c.MEMORY.SOURCE_REVIEW_SHA,
          'hol_evidence.py':c.MEMORY.EVIDENCE_SHA}
    files={};buffers={}
    for name,digest in pins.items():
        path=c.CLOUD/name;add_anchor(files,path,digest);buffers[name]=c.r.read_verified(path,digest)
    plan=c.r.protocol.strict_json(buffers['native-core-build-plan-v1.json'])
    review=c.r.protocol.strict_json(buffers['native-core-worker-independent-review-v1.json'])
    add_anchor(files,plan['worker']['frozen'],c.MEMORY.WORKER_SHA)
    return files,derive_default_contracts(plan,review)

def dependency_guard_inputs(plan):
    """Retain exact default receipt/evidence/output anchors before late replays.

    This only reads metadata. The unchanged actual auditors still authenticate
    the entire chains later. Bounds are checked before selecting large trees.
    """
    files,contracts=default_control_contracts();trees={};anchors={};reports={}
    for phase,item in plan['default_audits'].items():
        raw=c.r.read_verified(item['path'],item['sha256'])
        anchors[phase]={'raw':raw,'sha256':item['sha256']};reports[phase]=c.r.protocol.strict_json(raw)
        add_anchor(files,item['path'],item['sha256'])
    c.r.protocol.check_prerequisite_summaries(anchors)
    for phase,report in reports.items():
        contract=contracts[phase]
        if contract['evidence']!=str(c.PROOF/'native-core-jobs-v1'/phase):raise ValueError('wrong default evidence contract')
        receipt_path=c.MEMORY.canonical_receipt_path(report['receipt'],contract['evidence'])
        receipt=read_bound(receipt_path,report['receipt_sha256']);add_anchor(files,receipt_path,report['receipt_sha256'])
        completed_runner_gate(receipt)
        for key in ('command','cwd','inputs'):
            if receipt.get(key)!=contract[key]:raise ValueError('default receipt differs from frozen contract: '+key)
        if receipt.get('expected_outputs')!=contract['outputs'] or set(receipt['outputs'])!=set(contract['outputs']):
            raise ValueError('default receipt output contract differs')
        if {p.name for p in receipt_path.parent.iterdir()}!=set(receipt['evidence_files'])|{'receipt.json'}:
            raise ValueError('default raw evidence membership differs')
        output=Path(contract['output_directory'])
        if not output.is_relative_to(c.PROOF/'native-core-attempts') or output==c.PROOF/'native-core-attempts':
            raise ValueError('default output root outside selected proof workspace')
        trees[str(output)]=False;trees[str(receipt_path.parent)]=False
        for mapping in (receipt['inputs'],receipt['outputs']):
            for path,digest in mapping.items():add_anchor(files,path,digest)
        for name,digest in receipt['evidence_files'].items():
            if Path(name).name!=name or name in ('.','..'):raise ValueError('invalid default evidence member')
            if name=='receipt.json':raise ValueError('receipt cannot be its own raw evidence member')
            add_anchor(files,receipt_path.parent/name,digest)
        trees[str(c.origins()[phase])]=False
        trees[str(c.PROOF/'native-tools/lean'/c.profile(phase)['directory'])]=True
    return files,trees

def guard_aliases():
    return [Path('/bin'),Path('/usr/bin/sh'),*(Path('/usr/lib/git-core')/name for name in
            ('git-upload-pack','git-index-pack','git-pack-objects'))]

def _alias(path):
    value=path.lstat()
    if not stat.S_ISLNK(value.st_mode):raise ValueError('terminal expected system alias changed')
    target=os.readlink(path);resolved=str(path.resolve(strict=True))
    if _signature(path.lstat())!=_signature(value):raise ValueError('terminal system alias changed during read')
    return {'stat':_signature(value),'target':target,'resolved':resolved}

def capture_guard(files,trees,aliases):
    """Before any source/tool/default/origin replay, retain immutable summaries."""
    result={'files':{},'trees':{},'aliases':{}}
    for name,digest in sorted(files.items()):result['files'][name]=_regular(Path(name),digest)
    for name,links in sorted(trees.items()):
        snapshot=_tree(Path(name),links)
        result['trees'][name]={'allow_links':links,'entries':len(snapshot),'sha256':_mapping_digest(snapshot)}
    for path in aliases:result['aliases'][str(path)]=_alias(path)
    return result

def terminal_guard(spec):
    """One filesystem-only closure pass. No Git/tool/audit callbacks follow it.

    This detects persistent changes during the known validation hooks. It is
    not an atomic OS snapshot or a guarantee against arbitrary later writers.
    """
    for name,expected in spec['files'].items():
        if _regular(Path(name),expected['sha256'])!=expected:raise ValueError('terminal file identity differs: '+name)
    for name,expected in spec['trees'].items():
        actual=_tree(Path(name),expected['allow_links'])
        if len(actual)!=expected['entries'] or _mapping_digest(actual)!=expected['sha256']:
            raise ValueError('terminal complete tree differs: '+name)
    for name,expected in spec['aliases'].items():
        if _alias(Path(name))!=expected:raise ValueError('terminal system alias differs')
    return {'schema':'native_helper_stage_terminal_closure_v2','guarded_files':len(spec['files']),
            'trees':spec['trees'],'system_aliases':spec['aliases'],
            'scope':'filesystem-only terminal pass after all known provenance hooks; not an atomic global snapshot'}

def resource_gate(receipt,admission,samples,final):
    policy=c.stage_policy();c.require(receipt['policy']==policy,'wrong staging policy')
    head,paths,total=c.MEMORY.check_memory(admission)
    c.require(head>=policy['rss_cap_bytes']+policy['reserve_bytes'],'insufficient admitted headroom')
    final_head,_,_=c.MEMORY.check_memory(final,paths,total);c.MEMORY.check_oom_frame(admission,final)
    c.require(final_head>=policy['reserve_bytes'],'final visible reserve violated')
    c.MEMORY.check_sample_history(samples,admission,receipt['elapsed_seconds'])
    c.require(receipt['elapsed_seconds']<=policy['timeout_seconds'],'completed elapsed exceeds policy')
    peak=0;minimum=head;leader_row=c.process_identity(receipt['leader']);leader=leader_row['pid']
    c.require(leader_row['pgrp']==leader,'leader is not its owned group leader')
    for sample in samples:
        current,_,_=c.MEMORY.check_memory(sample['memory'],paths,total)
        members=sample['members'];c.require(type(members) is list,'invalid process members')
        seen=set();rss=0
        for member in members:
            c.process_identity(member)
            pid=member['pid'];c.require(type(pid) is int and pid>0 and pid not in seen,'invalid or duplicate process ID');seen.add(pid)
            c.require(type(member['pgrp']) is int and member['pgrp']==leader,'foreign group')
            if pid==leader:c.require(all(member[k]==leader_row[k] for k in ('ppid','pgrp','start_ticks')), 'sample leader identity changed')
            rss+=c.MEMORY.nonnegative_int(member['rss_bytes'],'member RSS')
        c.require(rss<=policy['rss_cap_bytes'] and current>=policy['reserve_bytes'],'sample violated resources')
        peak=max(peak,rss);minimum=min(minimum,current)
    c.require(c.MEMORY.nonnegative_int(receipt['sampled_peak_group_rss_bytes'],'peak RSS')==peak and
              c.MEMORY.nonnegative_int(receipt['minimum_headroom_bytes'],'minimum headroom')==minimum,'resource summary mismatch')
    return {'samples':len(samples),'peak_rss_bytes':peak,'minimum_headroom_bytes':minimum,
            'elapsed_seconds':receipt['elapsed_seconds'],'visible_oom_events_unchanged':True}

def command_gate(row,expected,index,control,parent,leader):
    c.process_identity(leader)
    c.require(type(parent) is int and parent>0 and parent==leader['ppid'] and leader['pgrp']==leader['pid'], 'invalid command leader/parent')
    c.require(row['argv']==expected and row['cwd']==str(c.ROOT) and
              row['environment']==c.git_environment(control),'Git command/environment differs')
    c.require(type(row['return_code']) is int and row['return_code']==0 and
              row['unexpected_descendants'] is False,'unsuccessful staging command')
    elapsed=row['elapsed_seconds']
    c.require(type(elapsed) in (int,float) and math.isfinite(elapsed) and 0<=elapsed<=1800,'invalid child elapsed')
    path=control/('command-%02d.log'%index)
    c.require(row['log']==str(path),'wrong Git log path')
    c.r.verified_file(path,row['log_identity']['sha256'])
    st=path.stat();sig=[st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns]
    c.require(sig==row['log_identity']['stat'] and st.st_nlink==1 and st.st_size==row['log_identity']['bytes']<=16*1024**2,'Git log identity/size changed')
    child=row['child']
    c.process_identity(child)
    c.require(child['pid'] not in (parent,leader['pid']) and child['start_ticks']>=leader['start_ticks'], 'child identity collision/order')
    c.require(child['ppid']==leader['pid'] and child['pgrp']==leader['pid'],'wrong recorded child parent/group')
    # A child may spawn Git helpers while running. None may survive direct-child
    # completion, including adopted/escaped visible descendants and zombies.
    before={p['pid']:p for p in row['before_reap']}
    after={p['pid']:p for p in row['after_reap']}
    for item in [*row['before_reap'],*row['after_reap']]:c.process_identity(item)
    c.require(len(before)==len(row['before_reap']) and set(before)=={leader['pid'],child['pid']} and
              len(after)==len(row['after_reap']) and set(after)=={leader['pid']},'leftover descendant evidence')
    for table in (before,after):
        c.require(all(table[leader['pid']][k]==leader[k] for k in ('ppid','pgrp','start_ticks')), 'worker identity changed')
    c.require(before[child['pid']]['start_ticks']==child['start_ticks'] and before[child['pid']]['ppid']==leader['pid'] and
              before[child['pid']]['pgrp']==leader['pid'] and before[child['pid']]['state']=='Z','child identity/state changed at reap')

def audit(plan_path,plan_sha,receipt_path,receipt_sha,auditor_sha):
    c.r.reject_overrides(__import__('os').environ)
    c.r.protocol.digest(auditor_sha)
    auditor_path=c.r.safe(Path(__file__))
    c.r.read_verified(auditor_path,auditor_sha)
    plan,plan_path=c.read_plan(plan_path,plan_sha)
    receipt_path=c.MEMORY.canonical_receipt_path(receipt_path,plan['evidence'])
    receipt=c.r.protocol.strict_json(c.r.read_verified(receipt_path,receipt_sha))
    completed_runner_gate(receipt)
    expected={'command':c.worker_argv(plan,plan_path,plan_sha),'cwd':str(c.ROOT),
              'inputs':c.inputs(plan,plan_path,plan_sha),'expected_outputs':c.outputs(plan),
              'policy':c.stage_policy(),'executable':plan['controls']['python'],'runner_sha256':c.FROZEN['linux_job.py']}
    for key,value in expected.items():c.require(receipt.get(key)==value,'runner contract differs: '+key)
    c.require(set(receipt['outputs'])==set(c.outputs(plan)), 'runner output map differs')
    for path,digest in {**receipt['inputs'],**receipt['outputs']}.items():c.r.verified_file(path,digest)
    c.verify_git_tools(plan)
    required={'request.json','admission.json','command.log','samples.jsonl','final-memory.json'}
    evidence=receipt['evidence_files'];c.require(type(evidence) is dict and required<=set(evidence),'missing raw evidence')
    c.require({p.name for p in receipt_path.parent.iterdir()}==set(evidence)|{'receipt.json'}, 'raw evidence membership differs')
    for name,digest in evidence.items():
        c.require(Path(name).name==name and name not in ('.','..'),'invalid evidence filename')
        c.r.verified_file(receipt_path.parent/name,digest)
    request=read_bound(receipt_path.parent/'request.json',evidence['request.json'])
    c.require(type(request.get('schema')) is int and request['schema']==1 and request.get('status')=='not_started' and
              request.get('exit_code','missing') is None and request.get('failure','missing') is None and
              request.get('proof_acceptance') is False and request.get('full_port_complete') is False, 'invalid raw request schema/status')
    for key,value in expected.items():c.require(request.get(key)==value,'raw request differs: '+key)
    resources=resource_gate(receipt,read_bound(receipt_path.parent/'admission.json',evidence['admission.json']),
        [c.r.protocol.strict_json(line) for line in c.r.read_verified(receipt_path.parent/'samples.jsonl',evidence['samples.jsonl']).splitlines()],
        read_bound(receipt_path.parent/'final-memory.json',evidence['final-memory.json']))
    run=Path(plan['run']);control=run/'control'
    record=read_bound(control/'stage.json',receipt['outputs'][str(control/'stage.json')])
    sources=read_bound(control/'sources.json',receipt['outputs'][str(control/'sources.json')])
    source_anchor=receipt['outputs'][str(control/'sources.json')]
    stage_anchor=receipt['outputs'][str(control/'stage.json')]
    c.require(record.get('schema')=='native_helper_source_stage_record_v1' and record.get('status')=='source_staged_not_built' and
              'error' not in record and record.get('plan')==str(plan_path) and record.get('plan_sha256')==plan_sha and
              record.get('inputs')==expected['inputs'],'wrong staging result')
    c.require(record.get('helper_builds_started') is False and record.get('proof_acceptance') is False and
              record.get('full_port_complete') is False and type(record.get('initial_project_artifact_reuse_count')) is int and
              record['initial_project_artifact_reuse_count']==0,'staging scope overstatement')
    c.require(record['sources_sha256']==c.sha(control/'sources.json'),'source snapshot linkage')
    contract=record['parent_contract'];leader=receipt['leader']
    c.require(contract['runner_pid']==leader['ppid'] and contract['worker_pid']==leader['pid'] and
              contract['worker_start_ticks']==leader['start_ticks'] and
              contract['request_path']==str(receipt_path.parent/'request.json') and
              contract['request_sha256']==evidence['request.json'],'parent/request linkage')
    # Retain validated anchors plus complete source/Git/control/raw/tool/default
    # tree identities BEFORE any later callback can mutate earlier-checked data.
    guarded_files,guarded_trees=dependency_guard_inputs(plan)
    for mapping in (receipt['inputs'],receipt['outputs']):
        for name,digest in mapping.items():add_anchor(guarded_files,name,digest)
    for name,digest in ((receipt_path,receipt_sha),(auditor_path,auditor_sha),(control/'started.json',record['started_sha256'])):
        add_anchor(guarded_files,name,digest)
    for name,digest in evidence.items():
        if name=='receipt.json':raise ValueError('receipt cannot be its own raw evidence member')
        add_anchor(guarded_files,receipt_path.parent/name,digest)
    for row in record['commands']:add_anchor(guarded_files,row['log'],row['log_identity']['sha256'])
    guarded_trees[str(run)]=False;guarded_trees[str(receipt_path.parent)]=False
    retained_guard=capture_guard(guarded_files,guarded_trees,guard_aliases())
    c.require({p.name for p in c.r.safe(run).iterdir()}=={'con-leche','con-agua','control'},'unexpected run entries')
    commands=[command for name,dest in c.projects(run).items() for command in c.clone_commands(name,c.origins()[name],dest)]
    c.require(len(record['commands'])==len(commands)==9,'incomplete source staging commands')
    for index,(row,command) in enumerate(zip(record['commands'],commands)):
        command_gate(row,command,index,control,leader['ppid'],leader)
    c.require(sum(row['elapsed_seconds'] for row in record['commands'])<=receipt['elapsed_seconds'], 'child durations exceed guarded interval')
    expected_control={'stage.json','started.json','sources.json','home','tmp','config',*(('command-%02d.log'%n) for n in range(9))}
    c.require({p.name for p in c.r.safe(control).iterdir()}==expected_control,'unexpected control files')
    for name in ('home','tmp','config'):
        directory=c.r.safe(control/name);c.require(directory.is_dir() and not any(directory.iterdir()),'unexpected private staging cache')
    started=read_bound(control/'started.json',record['started_sha256'])
    initial_keys={'schema','status','started_utc','plan','plan_sha256','inputs','parent_contract','prerequisites_before',
                  'origins_before','tool_before','commands','initial_project_artifact_reuse_count','acquisition',
                  'helper_builds_started','proof_acceptance','full_port_complete'}
    c.require(set(started)==initial_keys and started['status']=='staging' and started['commands']==[] and
              all(started[key]==record[key] for key in started if key not in ('status','commands')),'initial receipt changed')
    current=c.source_state(run,True)
    c.require(sources.get('schema')=='native_helper_fresh_sources_v1' and sources.get('sources')==current and
              sources.get('build_artifacts')=={} and type(sources.get('project_artifacts_inherited')) is int and
              sources['project_artifacts_inherited']==0,'fresh source state differs')
    git_now={name:c.core.file_inventory(project/'.git') for name,project in c.projects(run).items()}
    c.require(sources['git_files']==git_now,'staged Git object/config metadata changed')
    roots={name:c.helper_roots(name,tomllib.loads((project/'lakefile.toml').read_text()),c.source_inventory(name))
           for name,project in c.projects(run).items() if name!='Kraken'}
    c.require(sources['helper_roots']==roots,'helper roots differ from exact pinned sources/config')
    tools=c.tool_state();c.require(record['tool_before']==record['tool_after']==tools,'tool state differs')
    # Authenticate both actual completed defaults again; a worker summary is not
    # sufficient, and a current-tree change is a hard failure rather than reuse.
    prerequisites=c.prerequisite_gate(plan)
    c.require(record['prerequisites_before']==record['prerequisites_after']==prerequisites,'default audits differ')
    origin_now={name:c.core.verify_source(project,c.source_inventory(name),c.profile(name),name!='Kraken') for name,project in c.origins().items()}
    c.require(record['origins_before']==record['origins_after']==origin_now,'accepted source metadata differs')
    for path,digest in {**receipt['inputs'],**receipt['outputs']}.items():c.r.verified_file(path,digest)
    c.r.verified_file(receipt_path,receipt_sha)
    # All hook-capable provenance work is now over. Return only retained anchors
    # after the terminal closure, never fresh post-validation hashes.
    closure=terminal_guard(retained_guard)
    return {'schema':'native_helper_source_stage_audit_v2','status':'source_staging_audited_not_built',
            'plan':str(plan_path),'plan_sha256':plan_sha,'receipt':str(receipt_path),'receipt_sha256':receipt_sha,
            'auditor_sha256':auditor_sha,'sources_sha256':source_anchor,'stage_sha256':stage_anchor,
            'terminal_closure':closure,
            'prerequisites':prerequisites,'resource_evidence':resources,'helper_roots':roots,
            'fresh_source_files':{name:len(row['files']) for name,row in current.items()},
            'source_staging_authenticated':True,'helper_builds_started':False,'helper_build_accepted':False,
            'proof_acceptance':False,'full_port_complete':False}

def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    for name in ('plan','receipt'):parser.add_argument('--'+name,type=Path,required=True);parser.add_argument('--'+name+'-sha256',required=True)
    parser.add_argument('--auditor-sha256',required=True)
    args=parser.parse_args();print(__import__('json').dumps(audit(args.plan,args.plan_sha256,args.receipt,args.receipt_sha256,args.auditor_sha256),indent=2,sort_keys=True))

if __name__=='__main__':main()
