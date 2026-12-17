"""Reproduce the observed diff with CLI-only Git settings. No index edits."""
from pathlib import Path
import subprocess as sp, json, time, resource, hashlib, sys

d = Path(__file__).resolve().parent
mode, = sys.argv[1:]
overrides = {
    'base': [],
    'archives': ['-c','core.attributesFile='+str(d/'attrs')],
    'candidate': ['-c','core.attributesFile='+str(d/'candidate.attrs')],
    'memory': ['-c','core.packedGitLimit=64m','-c','core.packedGitWindowSize=16m'],
    'local': [],
}[mode]
argv = ['git', *overrides, '-c','diff.autoRefreshIndex=false','-c','diff.mnemonicPrefix=false',
        '-c','diff.noprefix=false','-c','core.quotePath=false','-c','safe.bareRepository=explicit',
        '-c','core.hooksPath=/dev/null','-c','core.fsmonitor=','diff','--no-ext-diff','--no-textconv',
        '--color=never','--src-prefix=a/','--dst-prefix=b/','aad90af9d4d0710759bdeb9bf1f989422a6bd036',
        '--find-renames','--raw','--no-abbrev','--numstat','-z']
mem=Path('/sys/fs/cgroup/memory.current')
before=peak=int(mem.read_bytes())
start=time.monotonic()
dest=d/(mode+'.raw')
with dest.open('xb') as out:
    with sp.Popen(argv,stdout=out) as proc:
        while proc.poll() is None:
            peak=max(peak,int(mem.read_bytes()))
            time.sleep(0.15)
        if proc.returncode: raise SystemExit(proc.returncode)
end=int(mem.read_bytes())
print(json.dumps(dict(mode=mode,seconds=round(time.monotonic()-start,3),before=before,
                      peak=max(end,peak),delta=max(end,peak)-before,end=end,peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                      bytes=dest.stat().st_size,sha256=hashlib.sha256(dest.read_bytes()).hexdigest())))
