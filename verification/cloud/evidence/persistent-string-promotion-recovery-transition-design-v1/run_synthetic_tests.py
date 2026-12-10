"""Bounded source-only design harness. Never reads operational proof evidence."""
import contextlib
import copy
import datetime
import hashlib
import io
import json
import pathlib
import sys

root=pathlib.Path(__file__).resolve().parent
model=root/'transition_model.py'
test=root/'test_transition_model.py'
result=root/'synthetic-test-results-v2.json'
access=root/'source-access-check-v2.json'
assert not result.exists() and not access.exists(), 'fresh evidence required'
observed=[]
allowed={str(model):'read',str(test):'read',str(result):'write',str(access):'write'}
def hook(event,args):
    if event=='open':
        path=str(pathlib.Path(args[0]).resolve()) if isinstance(args[0],(str,bytes,pathlib.Path)) else '<fd>'
        if path not in allowed:
            raise RuntimeError('prohibited source-design file access: '+path)
        observed.append({'path':path,'operation':allowed[path]})
    elif event.startswith(('subprocess.','socket.')) or event in ('os.system','os.posix_spawn','os.fork'):
        raise RuntimeError('prohibited source-design execution event '+event)
sys.addaudithook(hook)
source=test.read_bytes()
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(compile(source,str(test),'exec'),{'__name__':'__main__','__file__':str(test)})
report=json.loads(buf.getvalue())
with result.open('x') as f:
    f.write(buf.getvalue())
reads=sorted({r['path'] for r in observed if r['operation']=='read'})
check={'schema':'source_only_design_access_check_v1','read_paths':reads,'allowed_read_count':2,
       'prohibited_access_count':0,'process_network_or_artifact_access':False,
       'actual_gate_created':False,'compilation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with access.open('x') as f:
    json.dump(check,f,sort_keys=True,indent=2)
    f.write('\n')
print(json.dumps({'status':report['status'],'positives':report['positives'],'negatives':report['negatives'],
                  'model_sha256':report['model_sha256'],
                  'results_sha256':hashlib.sha256(buf.getvalue().encode()).hexdigest(),
                  'source_read_count':len(reads),'prohibited_access_count':0,'compilation_authorized':False}))
