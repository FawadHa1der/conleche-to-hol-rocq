import datetime, hashlib, json, os, pathlib, shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v5';O=E/'persistent-string-promotion-final-absence-root-launch-v6'
def read(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
template=read(H/'root-disposition-template.json','a8fc8fb175832e55ee1f2254ab0bf192c121d083156790e1297c5dde2928df3c')
command=read(H/'command-template.json','f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e')
review=read(C/'persistent-string-promotion-final-absence-root-source-review-v5.json','f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206')
assert review['source_review_passed']is True and review['blocking_findings']==[]
accepted=read(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a')
assert accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and accepted['actual_tool_terminal_exit_code']==0
assert accepted['proof_acceptance']is False and accepted['full_port_complete']is False
prepared=read(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json','2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d')
assert len(prepared)==14 and prepared['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689]
assert accepted['preparation_result']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'),'sha256':'2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d'}
assert not (E/'persistent-string-promotion-final-absence-v6').exists()
template['root_source_review']['sha256']='f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206'
template['prepared_result']['sha256']='2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d'
template['actual_preparation_accepted']=True;template['no_intervening_command_jobs']=True
template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();assert len(template)==10
request=save(C/'persistent-string-promotion-final-absence-root-disposition-v6.json',template)
argv=command['argv'];assert len(argv)==9 and argv[-1]is None and argv[6]==argv[7]==template['source']['sha256'] and argv[5]==template['source']['path'];argv[-1]=request['sha256']
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':50000}
save(O/'command-request.json',{'tool':'exec_command','arguments':args,'root_request':request,'actual_preparation_acceptance':{'path':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'),'sha256':'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a'},'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':request,'arguments':args},sort_keys=True))
