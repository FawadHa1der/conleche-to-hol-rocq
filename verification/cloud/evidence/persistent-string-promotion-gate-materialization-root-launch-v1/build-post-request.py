import hashlib,json,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-gate-materialization-root-launch-v1';H=E/'persistent-string-promotion-gate-materialization-root-post-source-v1'
def read(p,d=None):
    b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d;return json.loads(b),s
review,_=read(C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v1.json','c3c81fe4e462065e4e557d2d815851954d5dcb8eb9042d5b9ff7f6383aa0e752');assert review['source_review_passed']is True and review['blocking_findings']==[]
template,_=read(H/'command-template.json','b1d27c89067f0dd853aaf51015e02adb3490e9a1172445b585f3f75b162c5259')
collection,cs=read(O/'tool-terminal-collection.json');request,rs=read(C/'persistent-string-promotion-gate-materialization-root-request-v1.json','2996f9d6acc8db805cf9d944320b8092624201c5f605681525d73c5d93c84f87')
assert collection['direct_tool_terminal_collected']is True and type(collection['tool_result']['exit_code'])is int and collection['tool_result']['exit_code']==0
argv=list(template['argv']);assert len(argv)==10 and argv[-2:]==[None,None];argv[-2:]=[cs,rs]
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':5000}
(O/'post-command-request.json').open('x').write(json.dumps({'tool':'exec_command','arguments':args,'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2)+'\n')
print(json.dumps(args,sort_keys=True))
