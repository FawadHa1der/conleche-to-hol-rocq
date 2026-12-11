import datetime, hashlib, json, os, pathlib, shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v6';O=E/'persistent-string-promotion-final-absence-root-launch-v7'
def read(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
template=read(H/'root-disposition-template.json','f031a455a6529ae575aa48f7eda9674c46a873c7e68c198544e8df2d5573e873')
command=read(H/'command-template.json','e5c7ba843329f498362bd815e9686ddd4cdb8816b469b84c5f5644c75d88182c')
review=read(C/'persistent-string-promotion-final-absence-root-source-review-v6.json','898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a')
assert review['source_review_passed']is True and review['blocking_findings']==[]
accepted=read(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json','a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')
assert accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and accepted['actual_tool_terminal_exit_code']==0
assert accepted['proof_acceptance']is False and accepted['full_port_complete']is False
prepared=read(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json','17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09')
assert len(prepared)==14 and prepared['post_disposition_sessions']==[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]
assert accepted['preparation_result']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'),'sha256':'17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09'}
assert not (E/'persistent-string-promotion-final-absence-v7').exists()
template['root_source_review']['sha256']='898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a'
template['prepared_result']['sha256']='17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09'
template['actual_preparation_accepted']=True;template['no_intervening_command_jobs']=True
template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();assert len(template)==10
request=save(C/'persistent-string-promotion-final-absence-root-disposition-v7.json',template)
argv=command['argv'];assert len(argv)==9 and argv[-1]is None and argv[6]==argv[7]==template['source']['sha256'] and argv[5]==template['source']['path'];argv[-1]=request['sha256']
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':50000}
save(O/'command-request.json',{'tool':'exec_command','arguments':args,'root_request':request,'actual_preparation_acceptance':{'path':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'),'sha256':'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1'},'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':request,'arguments':args},sort_keys=True))
