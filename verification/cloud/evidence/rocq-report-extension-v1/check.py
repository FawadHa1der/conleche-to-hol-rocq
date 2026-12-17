from rocq_report_extension import joint,verify,digest,encode
from rocq_joint_review import EVIDENCE,pinned,sha
from pathlib import Path
import time
root=Path('verification/cloud')
assert sha(root/'rocq_report_extension.py')=='ed73ee18ea68db37d87a37f3d389b56f13afd1910ccc53261f4606efa427cf88'
d=EVIDENCE/'agua-worker-presize-build-v1'
name='agua-worker-presize-build-v2'
o=EVIDENCE/name
p=pinned((EVIDENCE/'agua-worker-pins-build-v3/coverage.json').read_bytes(),'edba12a7e264cfde4a295067f4a2e541a20a9764cb74f4325ea5d4e10e224a3c')
q=pinned((d/'queries.json').read_bytes(),'deb55b8446e28f083132c435f21fc16b1add0c70282dc0ae60d3d82ecd3c9abf')
c=pinned((d/'comparison.json').read_bytes(),'707302520e684738f84f7951b35cdcfbeb370ac50c506e542336a46a9637a186')
b=pinned((o/'comparison.json').read_bytes(),'5724bcb0bdda8929be8b6f75d3207cc161d7138d9a70607a21ac9f2627704f91')
assert b['edits']==['AguaLPendingRuleSum']
args=p,c,q,list(c['groups'])[:4],(20,338,1715,'7db36566a35e15d3c378c5803bc8bd692b0ec05d86447c4d57113c5bda9b30f8')
assert encode(verify(*args))==(d/'reports-preview.json').read_bytes()
print('Exact preview matched')
start=time.monotonic()
result=verify(*args,build=name,selection=(name,b))
elapsed=time.monotonic()-start
assert encode(result)==(o/'coverage.json').read_bytes() and digest(encode(result))=='e53264a9d5e3d839952e8aafb29e518d153a11cc7c28ae765e0e4e538b19a7c5'
print(name,'20 closed commands matched, 338 files, 1715 names',digest(encode(result)))
print('Original records verified in',round(elapsed,4),'seconds')
print('No compiler or kernel invocation. full_port_complete=false')
