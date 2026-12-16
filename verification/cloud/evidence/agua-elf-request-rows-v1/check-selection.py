"""Count exact source plans and candidate compiles. No object is trusted here."""
from pathlib import Path
import json

p=Path(__file__).resolve().parent.parent
native=Path('/workspace/.proof-native')
entries=json.loads((p/'agua-elf-request-rows-v1/plan.json').read_bytes())['modules']
for origin in ['agua-elf-install-branch-v1','agua-elf-print-request-v1','agua-pending-verdict-v10']:
    old=json.loads((p/origin/'plan.json').read_bytes())['modules']
    assert all(entries[n]==v for n,v in old.items())
    print(origin,len(old))
made=set()
for tag in ['agua-pending-verdict-v9','main-stop-race-v2','agua-checker-reset-guards-v12','linux-push-writer-repair-v4','x64-anonymous-v1']:
 m=json.loads((native/tag/'source-plan.json').read_bytes())['modules']
 ready={n for n,v in entries.items() if v==m.get(n) and (native/tag/'compiled'/(n+'.json')).exists()}
 print(tag,len(ready),len(ready-made))
 made.update(ready)
print('matching entries',len(made), 'unmatched',len(entries)-len(made))
