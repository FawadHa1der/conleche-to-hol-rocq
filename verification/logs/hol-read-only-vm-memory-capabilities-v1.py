from pathlib import Path
import json,os,datetime,time,hashlib,shutil
R=Path('/work/port');L=R/'verification/logs';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):
 p=Path(p)
 try:return p.read_text().strip()
 except(OSError,UnicodeDecodeError):return None
def fields(p):
 out={}
 for x in (read(p)or'').splitlines():
  if ':'in x:
   a,b=x.split(':',1);out[a]=b.strip()
 return out
status=fields('/proc/self/status');cap=int(status.get('CapEff','0'),16)
capbits={'CAP_SYS_ADMIN':21,'CAP_SYS_NICE':23,'CAP_SYS_PTRACE':19,'CAP_SYS_RESOURCE':24,'CAP_IPC_LOCK':14}
keys=['MemTotal','MemFree','MemAvailable','Buffers','Cached','SwapCached','Active(anon)','Inactive(anon)','Active(file)','Inactive(file)','AnonPages','SwapTotal','SwapFree','SReclaimable','SUnreclaim','Dirty','Writeback','Unevictable','Mlocked']
samples=[]
for _ in range(3):
 m=fields('/proc/meminfo');samples.append({'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),**{k:m.get(k)for k in keys}});time.sleep(1)
paths=['/sys/fs/cgroup/memory.current','/sys/fs/cgroup/memory.max','/sys/fs/cgroup/memory.high','/sys/fs/cgroup/memory.low','/sys/fs/cgroup/memory.swap.current','/sys/fs/cgroup/memory.swap.max','/sys/fs/cgroup/memory.swap.high','/sys/fs/cgroup/memory.events','/sys/fs/cgroup/memory.stat','/sys/fs/cgroup/memory.pressure']
interfaces=['/sys/fs/cgroup/memory.reclaim','/proc/18869/reclaim','/proc/11540/reclaim','/proc/sys/vm/drop_caches','/proc/sys/vm/swappiness']
vmnames=['swappiness','page-cluster','min_free_kbytes','watermark_scale_factor','overcommit_memory','overcommit_ratio','vfs_cache_pressure','compact_unevictable_allowed']
mods={str(p):read(p)for base in ['/sys/module/zswap/parameters','/sys/module/zram/parameters']for p in Path(base).glob('*')if p.is_file()}
zram=[]
for d in Path('/sys/block').glob('zram*'):
 zram.append({'device':str(d),'disksize':read(d/'disksize'),'mm_stat':read(d/'mm_stat'),'stat':read(d/'stat')})
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'read_only_capability_inventory_no_system_changes','kernel_release':read('/proc/sys/kernel/osrelease'),'kernel_version':read('/proc/version'),'proc_swaps':read('/proc/swaps'),'memory_samples':samples,'uid':os.geteuid(),'effective_capabilities_hex':status.get('CapEff'),'bounding_capabilities_hex':status.get('CapBnd'),'selected_effective_capabilities':{n:bool(cap&(1<<b))for n,b in capbits.items()},'self_cgroup':read('/proc/self/cgroup'),'cgroup_files':{p:read(p)for p in paths},'interfaces':[{'path':p,'exists':Path(p).exists(),'readable_by_current_process':os.access(p,os.R_OK),'writable_by_current_process':os.access(p,os.W_OK)}for p in interfaces],'vm_sysctls':{n:read('/proc/sys/vm/'+n)for n in vmnames},'compression_parameters':mods,'zram_devices':zram,'mounts_relevant':[x for x in(read('/proc/mounts')or'').splitlines()if any(w in x for w in ['cgroup','/proc/sys','/sys ','swap'])],'tmp_filesystem_bytes':dict(zip(['total','used','free'],shutil.disk_usage('/tmp'))),'limits':'Only reads, existence/access checks, and disk-usage queries were performed. No swap activation, reclaim, madvise, GC, server command, termination, restart, sysctl or cgroup write was attempted. Presence/access checks do not establish safety or authorization for mutation.'}
p=L/'hol-read-only-vm-memory-capabilities-v1.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print('READ ONLY VM CAPABILITIES',sha(p));print(json.dumps({k:out[k]for k in ['kernel_release','proc_swaps','selected_effective_capabilities','interfaces','vm_sysctls','compression_parameters','zram_devices']},indent=2))
