import datetime, hashlib, json, os, pathlib, shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v4';O=E/'persistent-string-promotion-final-absence-root-launch-v5'
def read(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
template=read(H/'root-disposition-template.json','c0b1c98bf57ef54db510aebe8a9ce8c2df2be63ed797a9c65ef92883cb8e88f8')
command=read(H/'command-template.json','735fec1aaa29ec4b9671650577a9151a67652931c3706b7f127239c1966fd8bb')
review=read(C/'persistent-string-promotion-final-absence-root-source-review-v4.json','a2cf62fd5dadaf73c48ac9b6a4c4cb46ad64558281b1760bfec17669304ae221')
assert review['source_review_passed']is True and review['blocking_findings']==[]
accepted=read(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json','3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1')
assert accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and accepted['actual_tool_terminal_exit_code']==0
assert accepted['proof_acceptance']is False and accepted['full_port_complete']is False
prepared=read(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json','c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6')
assert len(prepared)==14 and prepared['post_disposition_sessions']==[35992,46479,72360,87689]
assert accepted['preparation_result']=={'path':str(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'),'sha256':'c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6'}
assert not (E/'persistent-string-promotion-final-absence-v5').exists()
template['root_source_review']['sha256']='a2cf62fd5dadaf73c48ac9b6a4c4cb46ad64558281b1760bfec17669304ae221'
template['prepared_result']['sha256']='c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6'
template['actual_preparation_accepted']=True;template['no_intervening_command_jobs']=True
template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();assert len(template)==10
request=save(C/'persistent-string-promotion-final-absence-root-disposition-v5.json',template)
argv=command['argv'];assert len(argv)==9 and argv[-1]is None and argv[6]==argv[7]==template['source']['sha256'] and argv[5]==template['source']['path'];argv[-1]=request['sha256']
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':50000}
save(O/'command-request.json',{'tool':'exec_command','arguments':args,'root_request':request,'actual_preparation_acceptance':{'path':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'),'sha256':'3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1'},'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':request,'arguments':args},sort_keys=True))
