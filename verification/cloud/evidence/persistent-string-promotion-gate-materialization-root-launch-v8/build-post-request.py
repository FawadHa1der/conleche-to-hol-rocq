import hashlib,json,re,shlex,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-gate-materialization-root-launch-v8';H=O
def read(p,d=None):
    b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d;return json.loads(b),s
assert len(sys.argv)==3,'exact root post-helper source review SHA and writer request SHA required'
review_sha,request_sha=sys.argv[1:]
assert all(re.fullmatch('[0-9a-f]{64}',v)for v in (review_sha,request_sha))
review,_=read(C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v8.json',review_sha);assert review['source_review_passed']is True and review['blocking_findings']==[]
template,_=read(H/'post-command-template.json','6193ac29c3abfe9eb8fd57f1e614d993a2d8ce0d171bddc77b7bcde46d0f9178')
assert review['checked_files'].get('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py')=='33b6796d7771e5747cf3486bcc0d6de2deeac353d5d5525d1027e03c2b506cde' and review['checked_files'].get('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-root-launch-v8/post-command-template.json')=='6193ac29c3abfe9eb8fd57f1e614d993a2d8ce0d171bddc77b7bcde46d0f9178'
collection,cs=read(O/'tool-terminal-collection.json');request,rs=read(C/'persistent-string-promotion-gate-materialization-root-request-v8.json',request_sha)
assert collection['direct_tool_terminal_collected']is True and type(collection['tool_result']['exit_code'])is int and collection['tool_result']['exit_code']==0
argv=list(template['argv']);assert len(argv)==10 and argv[-2:]==[None,None];argv[-2:]=[cs,rs]
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':5000}
(O/'post-command-request.json').open('x').write(json.dumps({'tool':'exec_command','arguments':args,'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2)+'\n')
print(json.dumps(args,sort_keys=True))
