#!/usr/bin/env python3
"""Independent fictional guard cases with the author's fake APIs only."""
import ast
import copy
import hashlib
import json
from pathlib import Path

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
O=C/'evidence/persistent-string-promotion-guard-independent-v6'
source=C/'evidence/test-persistent-string-promotion-guard-v6.py'
text=source.read_text();assert hashlib.sha256(text.encode()).hexdigest()=='0d832a1a5bc3e8925b782cb2a67ddde5d002379c378f174f6aa12bbf973ec704'
first=text[:text.index("good('known-eight-exact-metadata-accepted-as-lower-bound-only'")]
second=text[text.index('# Full main dispatch under fake filesystem'):text.index("good('full-guard-all-source-pins-before-same-buffer-dispatch'")]
second=second.replace("    if kind=='preexisting-helper':fake_sys.modules['linux_job']=object()", "    if kind=='preexisting-helper':fake_sys.modules['linux_job']=object()\n    if kind=='peer-preexisting-snapshot':fake_sys.modules['hol_remaining100_snapshot_v2']=object()")
second=second.replace("        def fileno(self):fd[100]=self.path;return 100", "        def fileno(self):fd[100]=self.path;return 100\n        def read(self,size):\n            selected={str(base['LAUNCHER']),*[str(C/(name+'.py'))for name in base['HELPERS']]}\n            return super().read(3 if target=='peer-small-source-chunks'and self.path in selected else size)")
second=second.replace("            path=path_by_bytes[bytes(self.data)]", "            path=path_by_bytes[bytes(self.data)]\n            if kind=='peer-helper-arrives-before-dispatch'and path==concrete['expected_request']['path']:\n                fake_sys.modules['hol_remaining100_snapshot_v2']=object()")
ns={'__file__':str(source),'__name__':'peer_pure_guard_definitions'}
exec(compile(first+'\n'+second,'selected pure fixture setup','exec'),ns)
good,bad,full=ns['good'],ns['bad'],ns['full_case']
good('peer-multichunk-retains-exact-helper-and-launcher-bytes',lambda:full(target='peer-small-source-chunks'))
bad('peer-preexisting-snapshot-module-refused-before-any-code',lambda:full('peer-preexisting-snapshot'))
bad('peer-helper-appears-after-runtime-check-refused-before-any-code',lambda:full('peer-helper-arrives-before-dispatch'))
for index,row in enumerate(ns['known']['command_receipts']):
    bad('peer-original-known-receipt-byte-corruption-'+str(index),lambda row=row:full('corrupt-bytes',row['path']))
    for key in ['pid','pgrp','ppid','start_ticks','rss_bytes']:
        records=ns['receipts']();value=records[row['path']]['leader'][key];records[row['path']]['leader'][key]=float(value)
        bad('peer-known-leader-integer-coercion-%d-%s'%(index,key),lambda records=records:ns['check'](record=records))
    records=ns['receipts']();records[row['path']]['proof_acceptance']=True
    bad('peer-known-receipt-proof-claim-'+str(index),lambda records=records:ns['check'](record=records))
repo_pins=[path for path in ns['recipe_review']['checked_files']if Path(path).is_relative_to(C.parent.parent)]
for index in [0,len(repo_pins)//2,len(repo_pins)-1]:
    path=repo_pins[index]
    bad('peer-complete-recipe-map-corruption-'+str(index),lambda path=path:full('corrupt-bytes',path))
for field,value in [('session_id',42729.0),('actual_command_count',8.0),('all_command_receipts_listed',1),('unrecorded_child_group_identity',0)]:
    gate=ns['make_gate']();gate['intervening_jobs'][0][field]=value
    bad('peer-job-type-coercion-'+field,lambda gate=gate:ns['check'](gate))
gate=ns['make_gate']();gate['intervening_jobs'][0]['receipt_refs'][0]['extra']=None
bad('peer-known-descriptor-extra-key',lambda:ns['check'](gate))
gate=ns['make_gate']();gate['intervening_jobs'][0]['receipt_refs'].reverse()
good('peer-known-eight-order-independent-membership',lambda:ns['check'](gate))
for raw in [b'{"x":{"a":1,"a":1}}',b'[1e309]',b'[-1e309]',b'[NaN]',b'[Infinity]']:
    bad('peer-nested-or-nonfinite-JSON-'+repr(raw),lambda raw=raw:ns['base']['strict_json'](raw))
assert not ns['blocked']
record={'schema':'persistent_string_promotion_guard_v6_independent_pure_v1','cases':ns['cases'],
    'positive':sum(row.get('accepted',False)for row in ns['cases']),'negative':sum(row.get('rejected',False)for row in ns['cases']),
    'real_file_process_lock_audit_blockers_active':True,'prohibited_access_attempts':ns['blocked'],
    'synthetic_runtime_file_count':len(ns['files']),'actual_runtime_or_guard_launcher_helper_execution':False,
    'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
with(O/'independent-results.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:record[k]for k in ['positive','negative','synthetic_runtime_file_count']}))
