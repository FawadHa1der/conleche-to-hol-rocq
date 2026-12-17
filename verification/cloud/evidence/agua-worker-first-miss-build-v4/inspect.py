"""Check the exact v4 stop and the inputs and products retained in the full archive."""
import hashlib, json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
path = Path('/workspace/.proof-native') / here.name
def digest(file):
    return hashlib.file_digest(file.open('rb'),'sha256').hexdigest()
def require(value):
    if not value:
        raise ValueError('failure history mismatch')
def doc(file, pin=None):
    require(pin is None or digest(file) == pin)
    return json.loads(file.read_bytes())
driver=doc(here/'driver-exit.json')
require(driver['exit_code']==1 and driver['wait_status']==256 and driver['signal'] is None)
require(driver['result_sha256']=='6970a966f91dc05df3746b5d23b917920a5b4c1b1e8c00b517c941264d678df9')
r=doc(path/'result.json',driver['result_sha256'])
require(r['status']=='failed' and r['compile_only'] is True and r['compiled_modules']==['X64ReplyStatus'])
require(all(r[f] is False for f in ('proof_acceptance','full_port_complete','recursive_kernel_checked','partial_certificate_issued')))
require(len(r['reused_modules'])==6753 and len(r['blocked_modules'])==19 and list(r['failed_modules'])==['X64ReplyFinish'])
require(len(r['commands'])==8 and r['commands'][6]==r['failed_modules']['X64ReplyFinish'])
plan=doc(path/'source-plan.json')
require(len(plan['order'])==6791)
good=set(r['reused_modules']+r['compiled_modules'])
require(good=={f.stem for f in path.glob('*.vo')}=={f.stem for f in (path/'compiled').glob('*.json')})
for n in good:
    marker=doc(path/'compiled'/(n+'.json'))
    require(digest(path/(n+'.vo'))==marker['object_sha256'])
    if n!='X64ReplyStatus':
        origin=path.parent/'agua-worker-first-miss-build-v3'
        require(marker['kind']=='reused_successful_linux_compile')
        require(digest(origin/(n+'.vo'))==marker['object_sha256'])
        require(marker['origin_marker']==dict(path=str(origin/'compiled'/(n+'.json')),
            sha256=digest(origin/'compiled'/(n+'.json'))))
for n, row in plan['modules'].items():
    require(digest(path/(n+'.v'))==row['sha256'])
for i, ref in enumerate(r['commands']):
    f=Path(ref['receipt'])
    require(f.parent.parent==path/'evidence')
    c=doc(f,ref['receipt_sha256'])
    require(c['status']==(['command_passed_not_proof_accepted']*6+['command_failed','admission_refused'])[i])
    for field in ('inputs','outputs'):
        for name,h in c.get(field,{}).items():
            require(digest(Path(name))==h)
    for name,h in c['evidence_files'].items():
        require(digest(f.parent/name)==h)
    require(not c['proof_acceptance'] and not c['full_port_complete'])
    if i==5: require(c['outputs']=={str(path/'X64ReplyStatus.vo'):digest(path/'X64ReplyStatus.vo')})
    if i==6: require(c['command'][-1]=='X64ReplyFinish.v' and c['exit_code']==1)
    if i==7:
        a=doc(f.parent/'admission.json')
        bound=c['policy']['rss_cap_bytes']+c['policy']['reserve_bytes']
        require(c['command'][-1]=='AguaLPendingRuleRomCi.v' and c['exit_code'] is None
            and c['failure']=='RuntimeError: insufficient measured headroom for cap plus reserve'
            and a['effective_headroom_bytes']<bound==11*2**30)
        require(set(c['evidence_files'])=={'admission.json','request.json'} and not (f.parent/'command.log').exists())
        print('Measured headroom',a['effective_headroom_bytes'],'required',bound)
    print(i+1,c['status'],len(c['inputs']),c['elapsed_seconds'])
print('Verified',len(good),'objects of',len(plan['order']),'planned modules')
print('proof_acceptance=false full_port_complete=false')
