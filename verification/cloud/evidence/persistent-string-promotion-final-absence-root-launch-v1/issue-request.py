import datetime, hashlib, json, os, pathlib, shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v2';O=E/'persistent-string-promotion-final-absence-root-launch-v1'
def read(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
template=read(H/'root-disposition-template.json','635f588511f429c23a7dd246f33b5592ec6dff8c4d553c7d770dd55b60825c9e')
command=read(H/'command-template.json','deb3d6ecd0fcd315f878ca82da035735312042560e5be15939ddd4aa3d5c1c4b')
review=read(C/'persistent-string-promotion-final-absence-root-source-review-v2.json','ada460681415e7cdc89859c59371114a9ce60cdd4d7b8c25b6d92305d520647a')
assert review['source_review_passed']is True and review['blocking_findings']==[]
accepted=read(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json','dc76e7eabb2e5d3db4bfa6b3785992f388366ebdb96f297dd9fbfb4031a53e80')
assert accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and accepted['actual_tool_terminal_exit_code']==0
assert accepted['proof_acceptance']is False and accepted['full_port_complete']is False
prepared=read(E/'persistent-string-promotion-boundary-bindings-v8/preparation-result.json','d8984609fbfc85f2ddb213c3fadb826e3616449b9c9130df7503187729bc5b2f')
assert len(prepared)==14 and prepared['post_disposition_sessions']==[72360,87689]
assert accepted['preparation_result']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v8/preparation-result.json'),'sha256':'d8984609fbfc85f2ddb213c3fadb826e3616449b9c9130df7503187729bc5b2f'}
assert not (E/'persistent-string-promotion-final-absence-v1').exists()
template['root_source_review']['sha256']='ada460681415e7cdc89859c59371114a9ce60cdd4d7b8c25b6d92305d520647a'
template['prepared_result']['sha256']='d8984609fbfc85f2ddb213c3fadb826e3616449b9c9130df7503187729bc5b2f'
template['actual_preparation_accepted']=True;template['no_intervening_command_jobs']=True
template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();assert len(template)==10
request=save(C/'persistent-string-promotion-final-absence-root-disposition-v2.json',template)
argv=command['argv'];assert len(argv)==9 and argv[-1]is None;argv[-1]=request['sha256']
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':50000}
save(O/'command-request.json',{'tool':'exec_command','arguments':args,'root_request':request,'actual_preparation_acceptance':{'path':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json'),'sha256':'dc76e7eabb2e5d3db4bfa6b3785992f388366ebdb96f297dd9fbfb4031a53e80'},'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':request,'arguments':args},sort_keys=True))
