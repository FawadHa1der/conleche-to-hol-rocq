"""Pure, finite three-process Linux stage2 supervision contract.

No IO, process/resource observation or execution on import. Only the baseline,
its one proof child, and that child's one terminal child are permitted. The
OS adapter must supply complete process tables and independent raw /proc wait
statuses; process-written completion files alone cannot complete this machine.
"""
import copy
import math
import re

POLICY = {'runtime_seconds':1200,'generation_seconds':7200,'rss_cap_bytes':2**30,
          'reserve_bytes':7*2**30,'disk_floor_bytes':8*2**30,'sampling_seconds':0.1}
ROLES = ('baseline','proof','terminal')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def natural(value, positive=False):
    require(type(value) is int and value >= (1 if positive else 0), 'invalid natural')
    return value


def seconds(value):
    require(type(value) in (int,float) and math.isfinite(value) and value >= 0, 'invalid monotonic time')
    return value


def terminal_status(value):
    natural(value);require(value<=65535,'invalid terminal wait status range')
    require((value&255)==0 or (value&65280)==0 and 1<=(value&127)<=64,'stopped/continued/nonterminal wait status')
    return value


def parse_stat(raw, pid, page_size):
    """Linux proc_pid_stat fields including session and wait-format exit_code."""
    natural(pid,True);natural(page_size,True)
    require(type(raw) is str and raw.startswith(str(pid)+' (') and ') ' in raw, 'wrong stat PID/frame')
    fields=raw[raw.rfind(') ')+2:].split()
    require(len(fields)>=50,'missing Linux stat wait-status field')
    row={'pid':pid,'state':fields[0],'ppid':int(fields[1]),'pgrp':int(fields[2]),
         'session':int(fields[3]),'start_ticks':int(fields[19]),
         'rss_bytes':int(fields[21])*page_size,'wait_status':int(fields[49])}
    process(row)
    return row


def process(row):
    require(type(row) is dict and set(row)=={'pid','state','ppid','pgrp','session','start_ticks','rss_bytes','wait_status'}, 'wrong process fields')
    natural(row['pid'],True)
    for key in ('ppid','pgrp','session','start_ticks','rss_bytes','wait_status'):natural(row[key])
    require(type(row['state']) is str and row['state'] in ('R','S','D','Z','T','t','X','x','K','W','P','I','N'), 'unknown process state')
    require(row['wait_status']<=65535,'invalid wait status range')
    return row['pid'],row['start_ticks']


def table_rows(rows):
    require(type(rows) is list,'complete process table must be a list')
    table={}
    for row in rows:
        identity=process(row)
        require(identity[0] not in table,'duplicate process PID')
        table[identity[0]]=row
    return table


def owned(table, supervisor_pid, known):
    """Descendant/adopted/known/group union, including unknowns for refusal.

    Known is PID->start-time; PID reuse is an error, never a new admission.
    Group membership cannot confer lineage/admission and is included solely
    so an unrelated process entering an owned group is detected and refused.
    """
    for pid,start in known.items():
        require(pid not in table or table[pid]['start_ticks']==start,'owned PID reused')
    result=set(known)&set(table)
    result|={pid for pid,p in table.items()if p['ppid']==supervisor_pid}
    while True:
        groups={table[pid]['pgrp']for pid in result}
        extra={pid for pid,p in table.items()if p['ppid']in result or p['pgrp']in groups}
        require(supervisor_pid not in extra,'owned group collides with supervisor')
        if extra<=result:break
        result|=extra
    return {pid:table[pid]for pid in result}


def memory(raw, baseline=None):
    require(type(raw)is dict,'invalid raw memory')
    total=natural(raw['host_total_bytes'],True);available=natural(raw['host_available_bytes'])
    require(available<=total and raw['scope']=='visible cgroup v2 ancestors; host ancestors outside namespace are unobservable','wrong memory scope/availability')
    groups=raw['cgroups'];require(type(groups)is list and groups,'missing visible cgroups')
    paths=[g['path']for g in groups]
    require(all(type(p)is str and p.startswith('/')and '/..'not in p for p in paths)and len(paths)==len(set(paths)),'invalid cgroup ancestry')
    if baseline is not None:require(paths==[g['path']for g in baseline['cgroups']],'cgroup ancestry changed')
    headroom=available
    for i,group in enumerate(groups):
        usage=natural(group['usage_bytes']);limits=group['limits_bytes'];events=group['events']
        require(set(limits)=={'memory.max','memory.high'},'missing memory limits')
        for limit in limits.values():
            if limit is not None:headroom=min(headroom,max(0,natural(limit)-usage))
        for count in events.values():natural(count)
        for key in ('oom','oom_kill'):
            natural(events[key])
            if baseline is not None:require(events[key]==baseline['cgroups'][i]['events'][key],'cgroup OOM counter changed')
    require(raw['effective_headroom_bytes']==headroom and type(raw['effective_headroom_bytes'])is int,'false effective headroom')
    return headroom


def fail_closed(method):
    def checked(self,*args,**kwargs):
        try:return method(self,*args,**kwargs)
        except (ValueError,KeyError,TypeError)as exc:self.reject(str(exc))
    return checked


class Supervisor:
    """Admission, live ownership, zombie observation and terminal collection.

    This machine never treats a source assertion or child-written exit marker
    as an OS wait result. Terminal and proof zombies are held by control v3
    until the host records their exact status and sends the finite reap ACK.
    """
    def __init__(self, supervisor_pid, baseline_pid, expected_executable, nonce,
                 request_digest, generation_elapsed, admission_memory, free_disk):
        natural(supervisor_pid,True);natural(baseline_pid,True)
        require(supervisor_pid!=baseline_pid,'supervisor is baseline')
        require(type(expected_executable)is dict and set(expected_executable)=={'path','dev','ino','size','mtime_ns','ctime_ns','sha256'},'wrong executable frame')
        require(type(expected_executable['path'])is str and expected_executable['path'].startswith('/'),'invalid executable path')
        for key in ('dev','ino','size','mtime_ns','ctime_ns'):natural(expected_executable[key])
        for value in (nonce,request_digest,expected_executable['sha256']):
            require(type(value)is str and re.fullmatch('[0-9a-f]{64}',value),'invalid digest/nonce')
        seconds(generation_elapsed)
        require(generation_elapsed<POLICY['generation_seconds'],'generation budget exhausted before runtime')
        require(memory(admission_memory)>=POLICY['rss_cap_bytes']+POLICY['reserve_bytes'],'admission headroom refusal')
        require(natural(free_disk)>=POLICY['disk_floor_bytes'],'admission disk refusal')
        self.supervisor_pid=supervisor_pid;self.baseline_pid=baseline_pid
        self.executable=copy.deepcopy(expected_executable);self.nonce=nonce;self.request_digest=request_digest
        self.admission_memory=copy.deepcopy(admission_memory);self.generation_elapsed=generation_elapsed
        self.roles={};self.groups={};self.transitioned=set();self.last_table={};self.known={}
        self.phase='baseline';self.elapsed=0;self.sequence=0;self.events=[];self.samples=[]
        self.acknowledged=set();self.zombies={};self.reaped=set();self.reap_pending=set();self.failure=None
        self.termination_only={};self.terminal_complete=False;self.final_empty=False
        self.minimum_headroom=memory(admission_memory);self.peak_rss=0

    def event(self, kind, **payload):
        self.sequence+=1
        row={'sequence':self.sequence,'kind':kind,'elapsed_seconds':self.elapsed,**payload}
        self.events.append(copy.deepcopy(row));return row

    def reject(self, message):
        if self.failure is None:
            self.failure=message;self.phase='failed';self.event('failure',reason=message)
        raise ValueError(message)

    def identity(self, role, row, executable):
        require(executable==self.executable,'executable changed or unbound')
        pid,start=process(row)
        natural(start,True)
        parent=self.supervisor_pid if role=='baseline' else self.roles['baseline' if role=='proof' else 'proof']['pid']
        require(row['ppid']==parent,'wrong direct parent lineage')
        require(row['state']not in ('Z','X','x'),'new process already exited')
        if role=='baseline':require(pid==self.baseline_pid,'wrong launched baseline PID')
        require(pid not in self.known,'duplicate admitted process identity')
        self.roles[role]={'pid':pid,'start_ticks':start,'ppid':parent,'executable':copy.deepcopy(executable)}
        self.known[pid]=start
        self.event('observed_identity',role=role,identity=copy.deepcopy(self.roles[role]))

    def observe(self, rows, executables, raw_memory, free_disk, elapsed):
        """One complete-table sample. Unknown processes are never admitted.

        Exactly one pending direct child is allowed at each authorized fork
        boundary; before setsid it may retain the authenticated parent's group.
        It receives no ACK until its own SID=PGID=PID is observed and identity
        has been bound. This is the only allowed group transition.
        """
        require(self.failure is None,'failed supervisor cannot resume')
        try:
            elapsed=seconds(elapsed);require(elapsed>=self.elapsed,'monotonic time moved backwards')
            previous=self.samples[-1]['elapsed_seconds']if self.samples else 0
            require(elapsed-previous<=POLICY['sampling_seconds']+1e-9,'complete resource/identity sampling gap exceeded')
            self.elapsed=elapsed
            require(elapsed<=POLICY['runtime_seconds'] and self.generation_elapsed+elapsed<=POLICY['generation_seconds'],'runtime/generation deadline')
            table=table_rows(rows)
            subset=owned(table,self.supervisor_pid,self.known)
            if not self.roles:
                require(set(subset)=={self.baseline_pid},'unexpected initial child set')
                self.identity('baseline',subset[self.baseline_pid],executables.get(self.baseline_pid))
            allowed_role={'proof_pending':'proof','terminal_pending':'terminal'}.get(self.phase)
            extras=set(subset)-set(self.known)
            if extras:
                require(allowed_role is not None and allowed_role not in self.roles and len(extras)==1,'unknown or extra child/group member')
                pid=next(iter(extras));self.identity(allowed_role,subset[pid],executables.get(pid))
            for role,identity in self.roles.items():
                pid=identity['pid'];row=subset.get(pid)
                if row is None:
                    require(role in self.reaped or role in self.reap_pending,'lost process before durable observed status/reap')
                    continue
                require(row['start_ticks']==identity['start_ticks'] and row['ppid']==identity['ppid'],'changed identity/parent or unexpected adoption')
                if row['state']!='Z':require(executables.get(pid)==self.executable,'runtime executable changed')
                if role in self.zombies:
                    require(row['state']=='Z' and row['wait_status']==self.zombies[role]['wait_status'],'zombie identity/status changed')
                group=(row['pgrp'],row['session'])
                own=(pid,pid)
                if role=='baseline':require(group==own,'baseline is not its own process group/session')
                elif role in self.transitioned:require(group==own,'second or reversed setsid transition')
                else:
                    parent_role='baseline' if role=='proof' else 'proof'
                    parent_pid=self.roles[parent_role]['pid']
                    require(group in ((parent_pid,parent_pid),own),'unauthorized group/session transition')
                    if group==own:
                        self.transitioned.add(role);self.event('setsid_observed',role=role,pid=pid,start_ticks=row['start_ticks'])
                self.groups[role]=group
            headroom=memory(raw_memory,self.admission_memory)
            rss=sum(row['rss_bytes']for row in subset.values())
            require(headroom>=POLICY['reserve_bytes'],'live memory reserve violation')
            require(rss<=POLICY['rss_cap_bytes'],'global owned-union RSS cap violation')
            require(natural(free_disk)>=POLICY['disk_floor_bytes'],'live disk floor violation')
            self.minimum_headroom=min(self.minimum_headroom,headroom);self.peak_rss=max(self.peak_rss,rss)
            per_group={}
            for row in subset.values():per_group[row['pgrp']]=per_group.get(row['pgrp'],0)+row['rss_bytes']
            self.last_table=copy.deepcopy(subset)
            sample={'elapsed_seconds':elapsed,'memory':copy.deepcopy(raw_memory),'free_disk_bytes':free_disk,
                    'members':[copy.deepcopy(subset[p])for p in sorted(subset)],
                    'per_group_rss_bytes':{str(k):v for k,v in sorted(per_group.items())},'owned_union_rss_bytes':rss}
            self.samples.append(sample)
            return sample
        except (ValueError,KeyError,TypeError) as exc:
            self.reject(str(exc))

    def fresh_sample(self, now):
        now=seconds(now)
        require(self.samples and now>=self.elapsed and now-self.samples[-1]['elapsed_seconds']<=POLICY['sampling_seconds'],'ACK without fresh complete resource/identity sample')
        require(now<=POLICY['runtime_seconds']and self.generation_elapsed+now<=POLICY['generation_seconds'],'ACK outside global deadline')
        self.elapsed=now

    @fail_closed
    def acknowledge(self, role, process_file, validated_state_digest, now):
        """Return a finite write intent after caller's raw state audit.

        The state digest binds the independently decoded baseline/terminal
        state or the fixed request/input validation at proof admission. It is
        evidence identity, not a substitute for the adapter's actual checks.
        """
        require(self.failure is None,'ACK after failure')
        self.fresh_sample(now)
        expected_phase={'baseline':'baseline','proof':'proof_pending','terminal':'terminal_pending'}[role]
        require(self.phase==expected_phase and role in self.roles and role not in self.acknowledged,'unexpected/repeated ACK')
        require(role=='baseline' or role in self.transitioned,'ACK before authenticated setsid')
        identity=self.roles[role];pid=identity['pid'];row=self.last_table.get(pid)
        require(row is not None and row['state']not in ('Z','X','x'),'ACK for absent/exited process')
        expected_name={'baseline':'baseline','proof':'admission','terminal':'terminal-ready'}[role]
        require(process_file==[expected_name,str(pid),str(identity['ppid']),self.nonce,self.request_digest],'wrong nonce/request/PID/parent identity file')
        require(type(validated_state_digest)is str and re.fullmatch('[0-9a-f]{64}',validated_state_digest),'unbound raw state/input audit')
        require(memory(self.samples[-1]['memory'],self.admission_memory)>=POLICY['rss_cap_bytes']+POLICY['reserve_bytes'],'ACK headroom admission refusal')
        self.acknowledged.add(role)
        self.phase={'baseline':'proof_pending','proof':'proof_running','terminal':'terminal_exiting'}[role]
        filename={'baseline':'start.txt','proof':'admission-ack.txt','terminal':'shutdown.txt'}[role]
        return self.event('ack_write',role=role,path=filename,lines=[self.nonce,self.request_digest,str(pid)],validated_state_digest=validated_state_digest)

    @fail_closed
    def audited(self, audit_digest, process_file, now):
        require(self.failure is None and self.phase=='proof_running','audit out of order')
        self.fresh_sample(now)
        require(type(audit_digest)is str and re.fullmatch('[0-9a-f]{64}',audit_digest),'invalid exact audit digest')
        identity=self.roles['proof'];pid=identity['pid']
        require(process_file==['postaudit-ready',str(pid),str(identity['ppid']),self.nonce,self.request_digest],'wrong post-audit proof identity')
        require(memory(self.samples[-1]['memory'],self.admission_memory)>=POLICY['rss_cap_bytes']+POLICY['reserve_bytes'],'terminal fork headroom admission refusal')
        require(self.last_table[pid]['state']not in ('Z','X','x'),'terminal fork after proof exit')
        self.phase='terminal_pending';self.event('exact_audit_observed',audit_sha256=audit_digest)
        return self.event('terminal_fork_ack_write',role='proof',path='terminal-fork-ack.txt',lines=[self.nonce,self.request_digest,str(pid)])

    @fail_closed
    def zombie(self, role):
        require(self.failure is None,'zombie acceptance after failure')
        expected={'terminal':'terminal_exiting','proof':'proof_exiting','baseline':'baseline_exiting'}
        require(self.phase==expected[role] and role not in self.zombies,'unexpected/repeated zombie collection')
        identity=self.roles[role];row=self.last_table.get(identity['pid'])
        require(row is not None and row['state']=='Z' and row['start_ticks']==identity['start_ticks'],'no independently observed exact zombie identity')
        require(row['wait_status']==0,'nonzero/signal nested child OS wait status')
        self.zombies[role]=copy.deepcopy(row)
        self.event('os_zombie_status',role=role,process=copy.deepcopy(row))
        if role=='baseline':return None
        self.reap_pending.add(role)
        filename={'terminal':'terminal-child-reap-ack.txt','proof':'stage2-child-reap-ack.txt'}[role]
        return self.event('reap_ack_write',role=role,path=filename,lines=[self.nonce,self.request_digest,str(identity['pid'])])

    @fail_closed
    def reaped_child(self, role, parent_file, next_rows):
        require(self.failure is None and role in ('terminal','proof') and role in self.zombies and role not in self.reaped,'invalid nested reap')
        pid=self.roles[role]['pid']
        require(parent_file==[str(pid),'exit=0',self.nonce,self.request_digest],'parent wait report mismatch')
        table=table_rows(next_rows)
        require(pid not in table,'child still exists after parent-reap report')
        subset=owned(table,self.supervisor_pid,self.known)
        require(subset==self.last_table,'reap table differs from latest complete resource/identity sample')
        require(set(subset)<=set(self.known),'unknown child/group during parent reap')
        for current_role,item in self.roles.items():
            current=subset.get(item['pid'])
            if current is None:
                require(current_role==role or current_role in self.reaped or current_role in self.reap_pending,'lost other process during parent reap')
                continue
            require(current['start_ticks']==item['start_ticks']and current['ppid']==item['ppid'],'changed parent/identity during reap')
            require((current['pgrp'],current['session'])==self.groups[current_role],'changed group/session during reap')
        parent_role='proof' if role=='terminal' else 'baseline';identity=self.roles[parent_role]
        parent=table.get(identity['pid'])
        require(parent is not None and parent['start_ticks']==identity['start_ticks'],'reap report lost its actual parent')
        self.reaped.add(role);self.reap_pending.discard(role);self.phase='proof_exiting'if role=='terminal'else'baseline_exiting'
        return self.event('nested_reap_collected',role=role,os_wait_status=self.zombies[role]['wait_status'])

    @fail_closed
    def baseline_wait(self, pid, exit_code):
        require(self.failure is None and self.phase=='baseline_exiting' and 'baseline'in self.zombies,'baseline wait before observed final zombie')
        require(type(pid)is int and pid==self.baseline_pid and type(exit_code)is int and exit_code==0,'actual baseline wait failed')
        require(self.reaped=={'terminal','proof'},'baseline finished before all nested reaps')
        self.reaped.add('baseline');self.terminal_complete=True;self.phase='collected'
        return self.event('baseline_wait_collected',pid=pid,exit_code=exit_code)

    def failed(self, message, rows):
        """Failure can expand termination-only discovery, never admission."""
        if self.failure is None:self.failure=str(message);self.phase='failed';self.event('failure',reason=str(message))
        table=table_rows(rows)
        # PID reuse is refused for signaling. Keep the original identity in the
        # ledger, but do not assign the replacement process to this generation.
        safe={pid:start for pid,start in self.known.items()if pid not in table or table[pid]['start_ticks']==start}
        candidates={pid:row for pid,row in table.items()if pid in safe or row['ppid']==self.supervisor_pid}
        while True:
            extra={pid:row for pid,row in table.items()if row['ppid']in candidates}
            if set(extra)<=set(candidates):break
            candidates.update(extra)
        for pid,row in candidates.items():
            if pid in self.known and self.known[pid]!=row['start_ticks']:continue
            self.termination_only[(pid,row['start_ticks'])]=copy.deepcopy(row)
        return self.event('termination_only_discovery',members=[copy.deepcopy(v)for _,v in sorted(self.termination_only.items())])

    @fail_closed
    def finish(self, rows, final_memory, final_free_disk, elapsed, failure_waits=()):
        table=table_rows(rows);seconds(elapsed)
        require(elapsed>=self.elapsed,'terminal time moved backwards')
        headroom=memory(final_memory,self.admission_memory if self.failure is None else None)
        # Group/PID reuse after successful collection is not silently ignored.
        require(not owned(table,self.supervisor_pid,self.known),'final owned survivors or unknown adopted children')
        require(all(pid not in table or table[pid]['start_ticks']!=start for pid,start in self.termination_only),'termination-only survivor')
        if self.failure is None:
            require(self.terminal_complete and self.reaped==set(ROLES),'incomplete successful terminal collection')
            require(elapsed<=POLICY['runtime_seconds'] and self.generation_elapsed+elapsed<=POLICY['generation_seconds'],'terminal budget exceeded')
            require(natural(final_free_disk)>=POLICY['disk_floor_bytes'],'terminal disk floor violation')
            require(headroom>=POLICY['reserve_bytes'],'terminal headroom below reserve')
        else:
            require(type(failure_waits)is list and failure_waits,'missing durable failure wait collection')
            expected={(pid,start)for pid,start in self.known.items()}|set(self.termination_only)
            collected={}
            for row in failure_waits:
                require(type(row)is dict and set(row)=={'pid','start_ticks','wait_status','observation','reaped'},'wrong failure wait fields')
                identity=(natural(row['pid'],True),natural(row['start_ticks'],True))
                require(identity not in collected,'duplicate failure wait identity')
                terminal_status(row['wait_status'])
                require(row['observation']in ('host_wait','held_zombie_and_parent_reap','host_held_zombie_then_absent')and row['reaped']is True,'uncollected failure wait status')
                if identity[0]in self.known:require(self.known[identity[0]]==identity[1],'failure wait PID reused')
                roles=[role for role,item in self.roles.items()if(item['pid'],item['start_ticks'])==identity]
                if roles and roles[0]in self.zombies:require(row['wait_status']==self.zombies[roles[0]]['wait_status'],'failure status changed from observed zombie')
                if row['observation']=='held_zombie_and_parent_reap':
                    require(len(roles)==1 and roles[0]in self.reaped and roles[0]in self.zombies and roles[0]!='baseline','missing authenticated nested parent reap')
                if row['observation']=='host_held_zombie_then_absent':
                    require(len(roles)==1 and roles[0]in self.reap_pending and roles[0]in self.zombies and identity[0]not in table,'missing observed zombie/authorized reap/later absence')
                collected[identity]=row
            require(expected<=set(collected)and any(pid==self.baseline_pid for pid,start in collected),'incomplete failure terminal status coverage')
            require(set(collected)<=expected or not self.known and len(collected)==1 and next(iter(collected))[0]==self.baseline_pid,'unbound extra failure wait identity')
        self.elapsed=elapsed
        self.minimum_headroom=min(self.minimum_headroom,headroom)
        self.final_empty=True
        self.event('no_survivors_observed',failure_waits=list(failure_waits))
        return {'schema':'hol_stage2_linux_multigroup_supervisor_v1','status':'runtime_collected_not_proof_accepted'if self.failure is None else'failed_collected',
                'failure':self.failure,'policy':copy.deepcopy(POLICY),'roles':copy.deepcopy(self.roles),
                'events':copy.deepcopy(self.events),'samples':copy.deepcopy(self.samples),
                'zombies':copy.deepcopy(self.zombies),'reaped':sorted(self.reaped),
                'termination_only':[copy.deepcopy(v)for _,v in sorted(self.termination_only.items())],
                'minimum_headroom_bytes':self.minimum_headroom,'sampled_peak_owned_union_rss_bytes':self.peak_rss,
                'runtime_elapsed_seconds':elapsed,'generation_elapsed_seconds':self.generation_elapsed+elapsed,
                'final_memory':copy.deepcopy(final_memory),'final_free_disk_bytes':final_free_disk,
                'final_owned_set_empty':True,'external_supervisor_exit_collected':False,
                'scope':'three-process multi-group runtime observations only; source/provider/term review and root acceptance remain separate',
                'proof_acceptance':False,'full_port_complete':False}
