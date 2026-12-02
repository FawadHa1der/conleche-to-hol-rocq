import json,hashlib,ast
from pathlib import Path
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=W/'port/verification/logs';stem='rocq-parallel-install-spawn-prefix'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
p1=L/(stem+'-native-audit-proposal-v1.json');h1=L/(stem+'-native-kernel-v1.py');p2=L/(stem+'-native-audit-proposal-v2.json');h2=L/(stem+'-native-kernel-v2.py')
p=json.loads(p1.read_text());assert p['command'][10:12]==['-norec','ConLeche.SourceParallelPostCommitIO']
s=h1.read_text().replace(str(p1),str(p2));assert not h2.exists();h2.write_text(s)
p['command']=p['command'][:10]+p['command'][12:]
p['helper']=str(h2);p['helper_sha256']=sha(h2)
p['kernel_invocation'][1]=str(h2);p['review_invocation'][1]=str(h2)
p['derivation']={'preserved_unlaunched_v1':{str(p1):sha(p1),str(h1):sha(h1)},'correction':'Metadata-only command array correction: remove the accidentally copied old target SourceParallelPostCommitIO. The runner already constructed the exact two new targets and would reject v1 before checker launch. No checker or review helper was run on v1.','script':str(Path(__file__)),'script_sha256':sha(__file__),'source_objects_guards_and_monitor_unchanged':True}
assert not p2.exists();p2.write_text(json.dumps(p,indent=2)+'\n')
print('proposal',sha(p2),'helper',sha(h2))
