"""Prepare the existing collector source generator with the next closed routes."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v6';OLD=E/'persistent-string-promotion-final-absence-source-v5'
def save(name,raw):
 with(H/name).open('xb')as f:f.write(raw)
def main():
 root=(C/'persistent-string-promotion-final-absence-root-source-review-v5.json').read_bytes();assert hashlib.sha256(root).hexdigest()=='f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206'
 pin='ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4';assert json.loads(root)['checked_files'][str(OLD/'collector.py')]==pin
 old=(OLD/'build-source.py').read_text();tree=ast.parse(old)
 names={'digest','encode','save','record','key','assignment','rewrite','substitute'}
 funcs='\n\n'.join(ast.get_source_segment(old,n)for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names)
 assert len([n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names])==len(names)
 header='''"""Closed collector successor generation; never execute collector or scan."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-final-absence-source-v5';HERE=E/'persistent-string-promotion-final-absence-source-v6'
OLD_SHA='ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4'
CHANGES={
 'SELF':"E/'persistent-string-promotion-final-absence-source-v6/collector.py'",
 'OUT':"E/'persistent-string-promotion-final-absence-v7'",
 'ACTIVATION':"C/'persistent-string-promotion-final-absence-root-disposition-v7.json'",
 'ROOT_REVIEW':"C/'persistent-string-promotion-final-absence-root-source-review-v6.json'",
 'PREPARED':"E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'",
 'HISTORY':"E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json'"}
LITERALS={"value['post_disposition_sessions'],[35992,46479,64642,72360,73700,87689]":"value['post_disposition_sessions'],[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]",'len(leaders)==467':'len(leaders)==585','len(pids)==42':'len(pids)==59'}
'''
 main_source='''
def main():
    raw=(OLD/'collector.py').read_bytes();assert digest(raw)==OLD_SHA
    out,conservation=rewrite(raw);source=save(HERE/'collector.py',out)
    mapping={str(OLD/'collector.py'):source['path'],OLD_SHA:source['sha256'],str(C/'persistent-string-promotion-final-absence-root-disposition-v6.json'):str(C/'persistent-string-promotion-final-absence-root-disposition-v7.json'),str(C/'persistent-string-promotion-final-absence-root-source-review-v5.json'):str(C/'persistent-string-promotion-final-absence-root-source-review-v6.json'),str(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'):str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'),str(E/'persistent-string-promotion-final-absence-root-launch-v6/tool-terminal-collection.json'):str(E/'persistent-string-promotion-final-absence-root-launch-v7/tool-terminal-collection.json'),str(E/'persistent-string-promotion-final-absence-v6/outcome.json'):str(E/'persistent-string-promotion-final-absence-v7/outcome.json')}
    oldpins={'command-template.json':'f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e','root-disposition-template.json':'a8fc8fb175832e55ee1f2254ab0bf192c121d083156790e1297c5dde2928df3c','terminal-collection-contract.json':'3ee789d75b380179fb5f8a2b0cafd1112ce7a2353e82240c10634697828ba031'}
    templates={}
    for name,pin in oldpins.items():
        before=(OLD/name).read_bytes();assert digest(before)==pin
        templates[name]=record(HERE/name,substitute(json.loads(before),mapping))
    record(HERE/'conservation.json',conservation)
    save(HERE/'collector-delta.diff',''.join(difflib.unified_diff(raw.decode().splitlines(True),out.decode().splitlines(True),fromfile=str(OLD/'collector.py'),tofile=source['path'])).encode())
    result={'schema':'persistent_string_promotion_final_absence_source_generation_v6','source':source,'predecessor':{'path':str(OLD/'collector.py'),'sha256':OLD_SHA},'templates':templates,'ten_positive_sessions':[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689],'full_history_jobs':11,'genuine_null_session_preserved_by_preparation':True,'leader_count':585,'control_pid_count':59,'actual_prepared_history_sha256':None,'actual_preparation_or_scan_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    record(HERE/'source-generation.json',result);print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
'''
 save('build-source.py',(header+funcs+main_source).encode())
 test=(OLD/'test-source.py').read_text()
 mapping={'persistent-string-promotion-final-absence-source-v5':'persistent-string-promotion-final-absence-source-v6','persistent-string-promotion-final-absence-source-v4':'persistent-string-promotion-final-absence-source-v5',
 '[None,35992,46479,64642,72360,73700,87689]':'[None,20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]',
 '[35992,46479,64642,72360,73700,87689]':'[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]',
 'owned-fictional-seven-job-history':'owned-fictional-eleven-job-history','i%42':'i%59','range(467)':'range(585)','range(20000,20042)':'range(20000,20059)',
 'fictional 467 leader 42 control and six positive sessions accepted':'fictional585 leaders59 controls ten positive sessions accepted',
 'persistent_string_promotion_final_absence_source_v5_fictional_checks_v1':'persistent_string_promotion_final_absence_source_v6_fictional_checks_v1'}
 # All keys are replaced simultaneously to preserve distinct predecessor references.
 import re
 test=re.sub('|'.join(re.escape(k)for k in sorted(mapping,key=len,reverse=True)),lambda m:mapping[m.group()],test)
 save('test-source.py',test.encode())
 print(json.dumps({'generator_sha256':hashlib.sha256((header+funcs+main_source).encode()).hexdigest(),'source_only':True,'full_port_complete':False}))
if __name__=='__main__':main()
