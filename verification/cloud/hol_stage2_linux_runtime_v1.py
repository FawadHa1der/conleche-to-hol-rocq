"""SOURCE CANDIDATE: narrow three-process Linux stage2 runtime adapter.

There is deliberately no CLI and public activation always refuses: the
concrete accepted342/provider/binding reviewer does not yet exist. The inner
implementation is separate from linux_job and has no process-group bypass.
Do not import or execute this operational module for source-only tests.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import threading
import time
import types

from hol_stage2_linux_supervisor_v1 import Supervisor, POLICY, require, owned, table_rows, parse_stat, terminal_status
from hol_stage2_linux_runtime_contract_v1 import baseline_gate, postaudit_gate, terminal_gate, mapping_sha
from hol_remaining100_snapshot_v2 import Snapshot

JOB_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
SHARED_LOCK=Path('/workspace/.proof-linux/proof.lock')
INPUT_HELPERS=('hol_stage2_linux_runtime_v1.py','hol_stage2_linux_supervisor_v1.py',
               'hol_stage2_linux_runtime_contract_v1.py','hol_stage2_linux_audit_v1.py',
               'hol_remaining100_snapshot_v2.py','linux_job.py')
PROTOCOL_FILES={'baseline-identity.txt','baseline-units.txt','start.txt','baseline-child.txt',
    'admission-identity.txt','admission-ack.txt','postaudit-ready.txt','terminal-fork-ack.txt',
    'terminal-identity.txt','terminal-units.txt','terminal-ready.txt','shutdown.txt',
    'terminal-complete.txt','stage2-terminal-child.txt','terminal-child-reap-ack.txt',
    'terminal-child-exit.txt','stage2-complete.txt','stage2-child-reap-ack.txt',
    'stage2-child-exit.txt','baseline-complete.txt'}


def activate(*args,**kwargs):
    raise ValueError('source candidate only: concrete accepted342/provider binding, independent supervisor review and root activation are absent')


def _job_source():
    """Only the exact unchanged runner source supplies memory/subreaper helpers."""
    path=Path(__file__).absolute().parent/'linux_job.py';source=path.read_bytes()
    require(hashlib.sha256(source).hexdigest()==JOB_SHA,'changed shared runner helpers')
    module=types.ModuleType('_stage2_pinned_linux_job')
    module.__file__=str(path)
    exec(compile(source,str(path),'exec'),module.__dict__)
    require(module.DEFAULT_LOCK==SHARED_LOCK,'changed shared serial lock')
    return module


def _directory_sync(directory):
    fd=os.open(directory,os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW)
    try:os.fsync(fd)
    finally:os.close(fd)


def _exclusive(path,data):
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,'wb')as stream:
        stream.write(data);stream.flush();os.fsync(stream.fileno())
    _directory_sync(path.parent)


def _json(path,value):
    _exclusive(path,(json.dumps(value,sort_keys=True,indent=2)+'\n').encode())


def _read_regular(path,limit=1024*1024):
    before=path.lstat()
    require(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=limit,'nonregular/large protocol evidence')
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    def key(s):return(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    with os.fdopen(fd,'rb')as stream:
        require(key(os.fstat(stream.fileno()))==key(before),'changed protocol evidence before read')
        data=stream.read(limit+1)
        require(key(os.fstat(stream.fileno()))==key(before)and key(path.lstat())==key(before),'changed protocol evidence during read')
    require(len(data)<=limit and data.endswith(b'\n')and b'\r'not in data and b'\x00'not in data,'incomplete protocol framing')
    return data.decode('utf-8')


def _lines(directory,name):
    require(name in PROTOCOL_FILES,'unknown protocol filename')
    return _read_regular(directory/name,65536)[:-1].split('\n')


def _table():
    result=[];page_size=os.sysconf('SC_PAGE_SIZE')
    for entry in Path('/proc').iterdir():
        if entry.name.isdigit():
            try:raw=(entry/'stat').read_text()
            except (FileNotFoundError,ProcessLookupError):continue
            result.append(parse_stat(raw,int(entry.name),page_size))
    return result


def _one(pid):
    try:raw=Path('/proc',str(pid),'stat').read_text()
    except (FileNotFoundError,ProcessLookupError):return None
    return parse_stat(raw,pid,os.sysconf('SC_PAGE_SIZE'))


def _executable(pid,expected):
    magic=Path('/proc',str(pid),'exe')
    actual=os.readlink(magic)
    require(actual==expected['path'],'unexpected runtime executable origin')
    with magic.open('rb')as stream:
        before=os.fstat(stream.fileno())
        digest=hashlib.file_digest(stream,'sha256').hexdigest()
        after=os.fstat(stream.fileno())
    def frame(s):return{'path':actual,'dev':s.st_dev,'ino':s.st_ino,'size':s.st_size,'mtime_ns':s.st_mtime_ns,'ctime_ns':s.st_ctime_ns,'sha256':digest}
    require(frame(before)==frame(after)==expected,'runtime executable changed')
    return frame(after)


def _inputs(binding):
    snapshot=Snapshot()
    for path,digest in binding['inputs'].items():snapshot.file(path,digest)
    result=snapshot.finish()
    return {'input_map_sha256':mapping_sha(binding['inputs']),'terminal_observations':result}


def _pidfd_signal(pid,start_ticks,signum):
    try:fd=os.pidfd_open(pid)
    except ProcessLookupError:return False
    try:
        current=_one(pid)
        require(current is None or current['start_ticks']==start_ticks,'refusing signal to reused PID')
        if current is not None:
            signal.pidfd_send_signal(fd,signum)
            return True
        return False
    finally:os.close(fd)


def _validate_binding(binding,expected_sha):
    """Shape/hash checks only. The missing concrete binder remains essential."""
    fields={'schema','cwd','run_directory','evidence_directory','command','environment','inputs',
            'runtime_executable','nonce','request_digest','generation_started_monotonic',
            'baseline_state','baseline_units','load_units','audit_contract_path',
            'actual_origin_binding','actual_provider_binding','independent_source_review',
            'root_concrete_activation','full_port_complete','proof_acceptance'}
    require(type(binding)is dict and set(binding)==fields and mapping_sha(binding)==expected_sha,'wrong exact runtime binding')
    require(binding['schema']=='hol_stage2_linux_runtime_binding_v1' and binding['full_port_complete']is False and binding['proof_acceptance']is False,'wrong binding scope')
    for name in ('actual_origin_binding','actual_provider_binding','independent_source_review','root_concrete_activation'):
        require(type(binding[name])is dict and set(binding[name])=={'path','sha256'},'unfilled concrete authentication prerequisite')
        require(binding['inputs'].get(binding[name]['path'])==binding[name]['sha256'],'unbound concrete prerequisite bytes')
    for name in ('cwd','run_directory','evidence_directory','audit_contract_path'):
        path=Path(binding[name]);require(path.is_absolute()and '..'not in path.parts and str(path)==binding[name],'noncanonical runtime path')
    require(binding['run_directory']!=binding['evidence_directory'],'run and evidence directories overlap')
    require(type(binding['command'])is list and len(binding['command'])==2 and binding['command'][0]==binding['runtime_executable']['path'],'expected direct exact OCaml runtime and baseline bytecode')
    require(all(path in binding['inputs']for path in binding['command']),'unpinned runtime/link output')
    env=binding['environment'];require(type(env)is dict and set(env)=={'PATH','OCAMLLIB','OCAMLPATH','CAML_LD_LIBRARY_PATH','HOLLIGHT_DIR','HOME','TMPDIR','LANG','LC_ALL','TZ'},'wrong isolated runtime environment')
    require(all(type(k)is str and type(v)is str and '\x00'not in k+v for k,v in env.items()),'invalid environment')
    parent=Path(__file__).absolute().parent
    require(all(str(parent/name)in binding['inputs']for name in INPUT_HELPERS),'unbound supervisor/source helper')
    require(binding['inputs'][str(parent/'linux_job.py')]==JOB_SHA,'wrong shared runner pin')


def _supervise_bound(binding,expected_binding_sha):
    """Inner SOURCE implementation, not an activation entry point.

    A future reviewed binder must verify the semantics of all four prerequisite
    descriptors, complete provider/link closure and accepted342 provenance.
    Merely satisfying _validate_binding does not implement that missing binder.
    """
    _validate_binding(binding,expected_binding_sha)
    job=_job_source();initial_inputs=_inputs(binding)
    run=Path(binding['run_directory']);evidence=Path(binding['evidence_directory'])
    cwd=Path(binding['cwd']);guard=None;proc=None;engine=None
    stopped=threading.Event();faults=[];mutex=threading.RLock();monitor=None
    journal=None;sample_stream=None;log_stream=None;event_cursor=0;log_prefix=b''
    launched=False;launch_attempted=False;launching=False;cleanup_verified=False
    waits={};old_handlers={};cleanup_io_errors=[];run_owned=False;evidence_owned=False;emergency_known={}
    final={'status':'not_started','proof_acceptance':False,'full_port_complete':False}
    raw_request={'binding_sha256':expected_binding_sha,'binding':binding,'policy':POLICY,
                 'input_observations':initial_inputs,'proof_acceptance':False,'full_port_complete':False}
    def elapsed():return time.monotonic()-started
    def disk():return os.statvfs(evidence).f_bavail*os.statvfs(evidence).f_frsize
    def durable(stream,value):
        stream.write(json.dumps(value,sort_keys=True)+'\n');stream.flush();os.fsync(stream.fileno())
    def events():
        nonlocal event_cursor
        for row in engine.events[event_cursor:]:durable(journal,row)
        event_cursor=len(engine.events)
    def publish(intent):
        require(not faults and engine.failure is None,'protocol publication after observed failure/signal')
        events()
        require(not faults and engine.failure is None,'protocol publication after journal failure/signal')
        _exclusive(run/intent['path'],('\n'.join(intent['lines'])+'\n').encode())
        durable(journal,{'host_action':'exclusive_protocol_write_fsynced','path':intent['path'],'event_sequence':intent['sequence'],'elapsed_seconds':elapsed()})
    def text_log():
        nonlocal log_prefix
        data=(evidence/'command.log').read_bytes()
        require(data.startswith(log_prefix),'runtime log was truncated or rewritten')
        log_prefix=data
        return data.decode('utf-8')
    def identity_file(name,phase,role):
        item=engine.roles[role]
        value=_lines(run,name)
        require(value==[phase,str(item['pid']),str(item['ppid']),binding['nonce'],binding['request_digest']],'wrong completion identity')
        return value
    def fault(signum,frame):
        faults.append('received signal '+str(signum))
        # Signal handlers must never unwind cleanup/finally and release the
        # shared guard. The loop and every ACK publication inspect this flag;
        # repeated signals remain durable failure causes, not new exceptions.
    def sample_loop():
        try:
            while not stopped.is_set():
                with mutex:
                    try:
                        rows=_table();subset=owned(table_rows(rows),os.getpid(),engine.known)
                        images={pid:_executable(pid,binding['runtime_executable'])for pid,row in subset.items()if row['state']!='Z'}
                        # Identity transitions during image observation refuse
                        # this trial; they are never guessed from partial data.
                        for pid,row in subset.items():
                            again=_one(pid)
                            require(again is not None and (again['start_ticks'],again['ppid'],again['pgrp'],again['session'])==(row['start_ticks'],row['ppid'],row['pgrp'],row['session']),'unstable process identity sample')
                        sample=engine.observe(rows,images,job.memory_sample(),disk(),elapsed())
                        require({p.name for p in run.iterdir()}<=PROTOCOL_FILES,'unexpected protocol directory member')
                        durable(sample_stream,sample);events()
                    except BaseException as exc:
                        faults.append(type(exc).__name__+': '+str(exc))
                        try:engine.reject(faults[-1])
                        except ValueError:pass
                        return
                # Half-interval target leaves time for collection; the pure
                # contract refuses any actual complete-sample gap over0.1s.
                stopped.wait(POLICY['sampling_seconds']/2)
        except BaseException as exc:
            with mutex:
                faults.append(type(exc).__name__+': '+str(exc))
                try:engine.reject(faults[-1])
                except ValueError:pass
    def collect_direct_waits():
        while True:
            try:info=os.waitid(os.P_ALL,0,os.WEXITED|os.WNOHANG|os.WNOWAIT)
            except ChildProcessError:return
            if info is None:return
            current=_one(info.si_pid)
            require(current is not None and current['state']=='Z','direct wait lacks retained zombie identity')
            require(current['ppid']==os.getpid(),'waitid child is not directly owned')
            identity=(current['pid'],current['start_ticks'])
            if engine is not None:
                require(current['pid']not in engine.known or engine.known[current['pid']]==current['start_ticks'],'waitid PID reuse')
                engine.termination_only[identity]=dict(current)
                cleanup_record({'host_action':'failure_wait_identity_bound_before_reap','identity':list(identity)})
            else:emergency_known[current['pid']]=current['start_ticks']
            pid,status=os.waitpid(info.si_pid,0);terminal_status(status)
            require(pid==current['pid']and status==current['wait_status'],'direct wait differs from OS zombie status')
            waits[(pid,current['start_ticks'])]={'pid':pid,'start_ticks':current['start_ticks'],'wait_status':status,'observation':'host_wait','reaped':True}
            cleanup_record({'host_action':'failure_direct_wait','record':waits[(pid,current['start_ticks'])]})
            if proc is not None and pid==proc.pid:proc.returncode=os.waitstatus_to_exitcode(status)
    def harvest_pending():
        # A parent may already have reaped a held, host-observed zero-status
        # child just before failure. Harvest only its exact nonce-bound report,
        # stable actual parent and absent child; never synthesize a status.
        current=table_rows(_table())
        for role in list(engine.reap_pending):
            identity=engine.roles[role];parent_role='proof'if role=='terminal'else'baseline'
            parent=engine.roles[parent_role];actual_parent=current.get(parent['pid'])
            name='terminal-child-exit.txt'if role=='terminal'else'stage2-child-exit.txt'
            if identity['pid']not in current:
                observed=engine.zombies[role]
                require(observed['wait_status']==0,'pending reap lacks independently observed OS success')
                key=(identity['pid'],identity['start_ticks'])
                if key in waits and waits[key]['observation']=='host_wait':continue
                report=False
                if (run/name).exists()and actual_parent is not None and actual_parent['start_ticks']==parent['start_ticks']:
                    try:report=_lines(run,name)==[str(identity['pid']),'exit=0',binding['nonce'],binding['request_digest']]
                    except (ValueError,OSError,UnicodeError):report=False
                if report:
                    engine.reaped.add(role);engine.reap_pending.discard(role)
                    cleanup_record({'host_action':'failure_pending_parent_reap_collected','role':role,'identity':identity,'parent':dict(actual_parent)})
                else:
                    # Failure-only recovery of the waitpid→report-publication
                    # gap. The OS status was already observed while held. A
                    # later complete-table absence proves no survivor, but no
                    # parent success report is invented or accepted here.
                    waits[key]={'pid':identity['pid'],'start_ticks':identity['start_ticks'],'wait_status':observed['wait_status'],'observation':'host_held_zombie_then_absent','reaped':True}
                    cleanup_record({'host_action':'failure_held_zombie_absence_collected','role':role,'identity':identity,'parent_report_observed':False,'actual_parent_if_present':actual_parent})
        for role in engine.reaped:
            if role!='baseline':
                row=engine.zombies[role]
                waits[(row['pid'],row['start_ticks'])]={'pid':row['pid'],'start_ticks':row['start_ticks'],'wait_status':row['wait_status'],'observation':'held_zombie_and_parent_reap','reaped':True}
    def cleanup(reason):
        nonlocal cleanup_verified
        stopped.set()
        if monitor is not None:monitor.join()
        harvest_pending()
        # Never release the shared lock while an authenticated worker survives.
        # Cleanup can exceed the trial cap; that is recorded as failure, never
        # an extension of proof authority or a successful bounded run.
        while True:
            rows=_table();engine.failed(reason,rows);cleanup_events()
            for signum,grace in ((signal.SIGTERM,2.0),(signal.SIGKILL,5.0)):
                until=time.monotonic()+grace
                while True:
                    rows=_table();engine.failed(reason,rows);cleanup_events()
                    current=table_rows(rows)
                    for (pid,start),observed in list(engine.termination_only.items()):
                        row=current.get(pid)
                        if row is not None and row['start_ticks']==start and row['state']!='Z':
                            if _pidfd_signal(pid,start,signum):cleanup_record({'host_action':'pidfd_signal','pid':pid,'start_ticks':start,'signal':int(signum)})
                    collect_direct_waits()
                    harvest_pending()
                    left=owned(table_rows(_table()),os.getpid(),engine.known)
                    if not left:break
                    if time.monotonic()>=until:break
                    time.sleep(0.02)
                if not left:break
            if not left:
                result=engine.finish(_table(),job.memory_sample(),disk(),elapsed(),list(waits.values()))
                cleanup_events();cleanup_verified=True
                if cleanup_io_errors:
                    result['status']='failed_terminal_collected_evidence_incomplete'
                    result['cleanup_io_errors']=list(cleanup_io_errors)
                return result
            cleanup_record({'host_action':'cleanup_incomplete_lock_retained','survivors':list(left.values())})
    def cleanup_record(value):
        try:durable(journal,value)
        except BaseException as exc:cleanup_io_errors.append(type(exc).__name__+': '+str(exc))
    def cleanup_events():
        try:events()
        except BaseException as exc:cleanup_io_errors.append(type(exc).__name__+': '+str(exc))
    def emergency_cleanup(reason):
        nonlocal cleanup_verified
        # Covers Popen/constructor failure without assuming a machine exists.
        # Preexisting children were refused and this dedicated supervisor made
        # exactly one launch attempt; new direct/adopted descendants are solely
        # termination candidates, never authenticated proof admissions.
        while True:
            table=table_rows(_table())
            for pid,start in emergency_known.items():
                require(pid not in table or table[pid]['start_ticks']==start,'emergency PID reuse')
            members={pid:row for pid,row in table.items()if pid in emergency_known or row['ppid']==os.getpid()}
            while True:
                more={pid:row for pid,row in table.items()if row['ppid']in members}
                if set(more)<=set(members):break
                members.update(more)
            for pid,row in members.items():
                emergency_known[pid]=row['start_ticks']
                if row['state']!='Z':
                    if _pidfd_signal(pid,row['start_ticks'],signal.SIGKILL):cleanup_record({'host_action':'initialization_failure_pidfd_signal','pid':pid,'start_ticks':row['start_ticks']})
            collect_direct_waits()
            remaining=table_rows(_table())
            if not any(pid in remaining for pid in emergency_known)and not any(row['ppid']==os.getpid()for row in remaining.values()):
                require(set(waits)=={(pid,start)for pid,start in emergency_known.items()},'initialization failure wait coverage incomplete')
                cleanup_verified=True
                return {'status':'initialization_failure_terminal_collected','failure':reason,'waits':list(waits.values()),'final_owned_set_empty':True,'cleanup_io_errors':list(cleanup_io_errors),'proof_acceptance':False,'full_port_complete':False}
            time.sleep(.02)
    try:
        SHARED_LOCK.parent.mkdir(parents=True,exist_ok=True)
        fd=os.open(SHARED_LOCK,os.O_RDWR|os.O_CREAT|os.O_NOFOLLOW,0o600)
        guard=os.fdopen(fd,'a');require(stat.S_ISREG(os.fstat(fd).st_mode)and os.fstat(fd).st_nlink==1,'invalid shared lock inode')
        fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        require(not run.exists()and not evidence.exists(),'fresh absent run/evidence directories required')
        require(not any(row['ppid']==os.getpid()for row in _table()),'supervisor has preexisting children')
        initial_memory=job.memory_sample()
        from hol_stage2_linux_supervisor_v1 import memory
        require(memory(initial_memory)>=POLICY['rss_cap_bytes']+POLICY['reserve_bytes'],'prelaunch memory admission refused')
        require(os.statvfs(evidence.parent).f_bavail*os.statvfs(evidence.parent).f_frsize>=POLICY['disk_floor_bytes'],'prelaunch disk refused')
        generation_elapsed=time.monotonic()-binding['generation_started_monotonic']
        require(0<=generation_elapsed<POLICY['generation_seconds'],'generation budget unavailable')
        # Validate every deterministic machine-construction prerequisite before
        # a process can exist. Only its actual launched PID is filled later.
        preflight_disk=os.statvfs(evidence.parent).f_bavail*os.statvfs(evidence.parent).f_frsize
        Supervisor(os.getpid(),1 if os.getpid()!=1 else 2,binding['runtime_executable'],binding['nonce'],binding['request_digest'],generation_elapsed,initial_memory,preflight_disk)
        run.mkdir(mode=0o700);run_owned=True
        evidence.mkdir(mode=0o700);evidence_owned=True
        _json(evidence/'request.json',raw_request);_json(evidence/'admission.json',initial_memory)
        journal=(evidence/'events.jsonl').open('x');sample_stream=(evidence/'samples.jsonl').open('x')
        log_stream=(evidence/'command.log').open('xb')
        job.enable_subreaper()
        for signum in (signal.SIGINT,signal.SIGTERM):old_handlers[signum]=signal.signal(signum,fault)
        started=time.monotonic()
        launch_attempted=True;launching=True
        try:
            proc=subprocess.Popen(binding['command'],cwd=cwd,env=binding['environment'],stdin=subprocess.DEVNULL,stdout=log_stream,stderr=subprocess.STDOUT,start_new_session=True)
            launched=True
            engine=Supervisor(os.getpid(),proc.pid,binding['runtime_executable'],binding['nonce'],binding['request_digest'],generation_elapsed,initial_memory,preflight_disk)
        finally:launching=False
        require(not faults,'signal during baseline launch')
        monitor=threading.Thread(target=sample_loop,name='stage2-owned-union-monitor',daemon=False);monitor.start()
        baseline=post=terminal=None
        contract=Path(binding['audit_contract_path']).read_bytes()
        while True:
            require(not faults,'supervisor failure: '+repr(faults))
            with mutex:phase=engine.phase;roles=dict(engine.roles);latest=dict(engine.last_table)
            if phase=='baseline' and 'baseline'in roles and (run/'baseline-units.txt').exists():
                log=text_log()
                if 'CLOUD_STAGE2_STATE_END\tBASELINE\t'in log:
                    baseline=baseline_gate(log,binding['baseline_state'],_read_regular(run/'baseline-units.txt'),binding['baseline_units'])
                    _inputs(binding)
                    with mutex:publish(engine.acknowledge('baseline',_lines(run,'baseline-identity.txt'),baseline['validation_sha256'],elapsed()))
            elif phase=='proof_pending' and 'proof'in roles and (run/'admission-identity.txt').exists():
                checked=_inputs(binding)
                with mutex:publish(engine.acknowledge('proof',_lines(run,'admission-identity.txt'),mapping_sha(checked),elapsed()))
            elif phase=='proof_running' and (run/'postaudit-ready.txt').exists():
                post=postaudit_gate(text_log(),contract,baseline['state']);_inputs(binding)
                with mutex:publish(engine.audited(post['validation_sha256'],_lines(run,'postaudit-ready.txt'),elapsed()))
            elif phase=='terminal_pending' and 'terminal'in roles and (run/'terminal-ready.txt').exists():
                terminal=terminal_gate(text_log(),contract,baseline['state'],post['state'],_read_regular(run/'terminal-units.txt'),baseline['units'],binding['load_units'])
                _inputs(binding)
                with mutex:
                    identity_file('terminal-identity.txt','terminal','terminal')
                    publish(engine.acknowledge('terminal',_lines(run,'terminal-ready.txt'),terminal['validation_sha256'],elapsed()))
            elif phase in ('terminal_exiting','proof_exiting'):
                role='terminal'if phase=='terminal_exiting'else'proof';pid=roles[role]['pid']
                with mutex:
                    if role not in engine.zombies and latest.get(pid,{}).get('state')=='Z':
                        identity_file('terminal-complete.txt'if role=='terminal'else'stage2-complete.txt','terminal-complete'if role=='terminal'else'stage2-complete',role)
                        publish(engine.zombie(role))
                    name='terminal-child-exit.txt'if role=='terminal'else'stage2-child-exit.txt'
                    if role in engine.reap_pending and (run/name).exists() and pid not in engine.last_table:
                        engine.reaped_child(role,_lines(run,name),list(engine.last_table.values()));events()
            elif phase=='baseline_exiting' and latest.get(proc.pid,{}).get('state')=='Z':
                with mutex:
                    identity_file('baseline-complete.txt','baseline-complete','baseline')
                    engine.zombie('baseline');events()
                    exit_code=proc.wait()
                    observed=engine.zombies['baseline']
                    waits[(proc.pid,observed['start_ticks'])]={'pid':proc.pid,'start_ticks':observed['start_ticks'],'wait_status':observed['wait_status'],'observation':'host_wait','reaped':True}
                    engine.baseline_wait(proc.pid,exit_code);events()
                stopped.set();monitor.join()
                require(not faults,'monitor failed at terminal collection')
                _inputs(binding)
                final=engine.finish(_table(),job.memory_sample(),disk(),elapsed());events()
                cleanup_verified=True;break
            time.sleep(0.01)
        final['baseline_validation']=baseline;final['postaudit_validation']=post;final['terminal_validation']=terminal
    except BaseException as exc:
        if launched and engine is not None:
            final=cleanup(type(exc).__name__+': '+str(exc))
        else:
            final={'status':'refused_or_failed_before_supervisor_initialization','failure':type(exc).__name__+': '+str(exc),'proof_acceptance':False,'full_port_complete':False}
            if launch_attempted:final=emergency_cleanup(final['failure'])
    finally:
        stopped.set()
        if monitor is not None:monitor.join()
        # A cleanup exception must not unwind the local lock handle while a
        # worker survives. Keep the actual file object alive and retry; even
        # a failed journal write must not suppress termination or collection.
        while launch_attempted and not cleanup_verified:
            try:
                reason=final.get('failure','cleanup/terminal collection incomplete')
                final=cleanup(reason)if engine is not None else emergency_cleanup(reason)
            except BaseException as exc:
                cleanup_record({'host_action':'cleanup_retry_lock_retained','failure':type(exc).__name__+': '+str(exc)})
                time.sleep(0.1)
        for signum,handler in old_handlers.items():signal.signal(signum,handler)
        try:
            if launch_attempted:require(cleanup_verified,'shared lock retained: cleanup not verified')
            for stream in (log_stream,journal,sample_stream):
                if stream is not None:stream.flush();os.fsync(stream.fileno());stream.close()
            if evidence_owned:
                final['binding_sha256']=expected_binding_sha
                final['evidence_files']={p.name:hashlib.sha256(p.read_bytes()).hexdigest()for p in evidence.iterdir()if p.is_file()}
                _json(evidence/'receipt.json',final)
                _directory_sync(evidence)
        finally:
            if guard is not None and (not launch_attempted or cleanup_verified):guard.close()
    return final
