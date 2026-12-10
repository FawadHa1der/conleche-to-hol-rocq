import datetime, hashlib, json, os, pathlib, shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v3';O=E/'persistent-string-promotion-final-absence-root-launch-v2'
def read(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
template=read(H/'root-disposition-template.json','1823862f310774add81960b94c620392072059f442db3918a8d43a3b33e07818')
command=read(H/'command-template.json','01b20f032c563d03e0a675ca71b4c87f8073fbb4bac2f1fcc41431424fbc6233')
review=read(C/'persistent-string-promotion-final-absence-root-source-review-v3.json','5a9b2aa7f464d79128a2d0b7310e96b2bd1cbf6b571e33994423dd5b32a5dd3c')
assert review['source_review_passed']is True and review['blocking_findings']==[]
accepted=read(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v2.json','d36fbb63a31709af030d360445ae97bb01e61577d34812f7ac08d97768859e43')
assert accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and accepted['actual_tool_terminal_exit_code']==0
assert accepted['proof_acceptance']is False and accepted['full_port_complete']is False
prepared=read(E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json','d3e4a7386f7720d3cf6364558a5a5d69b215256290472f9dbcf0b4d362db849d')
assert len(prepared)==14 and prepared['post_disposition_sessions']==[72360,87689]
assert accepted['preparation_result']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json'),'sha256':'d3e4a7386f7720d3cf6364558a5a5d69b215256290472f9dbcf0b4d362db849d'}
assert not (E/'persistent-string-promotion-final-absence-v2').exists()
template['root_source_review']['sha256']='5a9b2aa7f464d79128a2d0b7310e96b2bd1cbf6b571e33994423dd5b32a5dd3c'
template['prepared_result']['sha256']='d3e4a7386f7720d3cf6364558a5a5d69b215256290472f9dbcf0b4d362db849d'
template['actual_preparation_accepted']=True;template['no_intervening_command_jobs']=True
template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();assert len(template)==10
request=save(C/'persistent-string-promotion-final-absence-root-disposition-v3.json',template)
argv=command['argv'];assert len(argv)==9 and argv[-1]is None;argv[-1]=request['sha256']
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':50000}
save(O/'command-request.json',{'tool':'exec_command','arguments':args,'root_request':request,'actual_preparation_acceptance':{'path':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v2.json'),'sha256':'d36fbb63a31709af030d360445ae97bb01e61577d34812f7ac08d97768859e43'},'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':request,'arguments':args},sort_keys=True))
