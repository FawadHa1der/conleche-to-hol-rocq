"""Adapt our prior finite reviewer; target preservation sources are never executed."""
from pathlib import Path
import ast,hashlib,json,re
O=Path(__file__).parent;E=O.parent;old=E/'persistent-string-promotion-generation6-preservation-independent-source-v1/review-source.py';s=old.read_text()
def change(a,b):
 global s
 assert a in s,a;s=s.replace(a,b)
s=s.replace('generation6','GENERATION7').replace('generation5','generation6').replace('GENERATION7','generation7')
s=s.replace('linux-persistent-string-promotion-v6','linux-persistent-string-promotion-v7').replace('persistent-string-promotion-actual-launch-v6','persistent-string-promotion-actual-launch-v7')
change('import ast,collections,copy,datetime,hashlib,json,math,re,shlex','import argparse,ast,collections,copy,datetime,hashlib,json,math,re,shlex')
start=s.index("manifest=docref(");end=s.index("params=doc(H/",start)
s=s[:start]+'''parser=argparse.ArgumentParser();parser.add_argument('--configuration-path',required=True);parser.add_argument('--configuration-sha256',required=True);args=parser.parse_args()
config=docref({'path':args.configuration_path,'sha256':args.configuration_sha256})
manifest=docref(config['manifest']);freeze=docref(config['freeze'])
mpins=manifest['checked_source_and_retained_metadata'];check('finite exact source metadata members',len(mpins)==manifest['file_count'] and 0<len(mpins)<512)
total=0
for p,d in mpins.items():
    data=raw(p,d);check('exact finite member size '+p,len(data)==manifest['file_sizes'][p]);total+=len(data)
check('exact finite source metadata total bytes',total==manifest['total_bytes'])
check('payload declarations never dereferenced',manifest['runtime_payload_maps_dereferenced']is False and manifest['worker_or_launcher_executed']is False)
known={'worker.py':config['worker']['sha256'],'launch-recipe.json':config['recipe']['sha256']}
for name,pin in known.items():check('exact concrete candidate '+name,checked[str(H/name)]==pin)
check('exact root launcher candidate',checked[str(RH/'launch.py')]==config['launcher']['sha256'])
check('exact root command template',checked[str(RH/'command-template.json')]==config['template']['sha256'])
'''+s[end:]
changes={
 'd73d4192bf085996e2a7603ac35bc06857aff9b5b3d211620fc50724f60cab37':'e7b5515cdc1ea5c249836999ed8c10b3c02cf55eefa6d3b31980f94989ba9834',
 "params['complete_history']['sha256']=='73f6559974fd324808a39b9f75dd4e75b4dfb28eb815b9b6eab8c33eed70831a'":"params['complete_history']==config['history']",
 'd1efcdb601637fba92cb0c8bd2910233e557a041ac4f7b560101fa912e27db40':'d92fe342c826721785a5fa635a53e3ad0efa8615646eb7c98396cb0de7ece100',
 "'resource_stopped':1":"'command_failed':1",
 "failed['status']=='resource_stopped'and type(failed['exit_code'])is int and failed['exit_code']==-15 and failed['failure']=='RuntimeError: wall time cap'and failed['elapsed_seconds']==300.14434465199884 and failed['stop_action']==[{'pid':132797,'signal':15,'start_ticks':4915789}]":"failed['status']=='command_failed'and type(failed['exit_code'])is int and failed['exit_code']==1 and failed['failure']=='RuntimeError: nonzero command exit'and failed['elapsed_seconds']==0.6428923299972666 and 'stop_action'not in failed and root['stop_action']is None and peer['stop_action']==[]",
 '7514f8eea667cc6a709c51f2daae7c619f49ee48e823fe11e16a7d7400a121f4':'2d85ff82b6ecfe8543b27228fd4d639e0b4129975419a740cca6221ce8d1088d',
 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855':'80f0e8e653fe5fd4125b8e30ad168991090eb2a559b751404f1511223125c980',
 'f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f':'a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab',
 "history['jobs'][:7]":"history['jobs'][:11]","len(history['jobs'])==8":"len(history['jobs'])==12",
 '70628':'48634','[132226,132228,132229,132230,132233]':'[166343,166345,166346,166347,166363]',
 '[(132230,132229),(132229,132228),(132228,132226),(132226,599),(599,0)]':'[(166347,166346),(166346,166345),(166345,166343),(166343,599),(599,0)]','{132233}':'{166363}',
 "len(root['retained_copies'])==147":"len(root['retained_copies'])==148",
 'persistent-string-promotion-launcher-candidate-v11.json':'persistent-string-promotion-launcher-candidate-v12.json',
 'persistent-string-promotion-linux-source-pins-v6.json':'persistent-string-promotion-linux-source-pins-v7.json',
 '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d':'809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617',
 "('AguaLArenaPoolCopy0Loop','9b8d":"('AguaLArenaNameStringPromotionPreparation','a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'),('AguaLArenaPoolCopy0Loop','9b8d",
 "and len(pins)==3112":"and len(pins)==config['worker_pin_count']",
 "changed={'BUILD','OUTER','DEST','FAILED','COLLECTION','TEMPLATE','HISTORY','PINS'}":"changed={'BUILD','OUTER','DEST','FAILED','COLLECTION','TEMPLATE','HISTORY','PINS','SOURCE'}",
 "'HISTORY':params['complete_history']['path']}":"'HISTORY':params['complete_history']['path'],'SOURCE':str(R/'rocq/AguaLArenaNameStringPromotionPreparation.v')}",
 'persistent-string-promotion-failure-v6':'persistent-string-promotion-failure-v7',
 "and len(expectedinputs)==3114":"and len(expectedinputs)==config['runner_input_count']",
 "'declared_worker_pins':3112,'declared_runner_inputs':3114":"'declared_worker_pins':len(pins),'declared_runner_inputs':len(expectedinputs)"}
for a,b in changes.items():change(a,b)
numbers={'951':'956','115':'118','574':'589','114':'117','689':'692','112':'115','1266':'1269','12411':'12441','718':'721','99063667':'97433822','467':'585','582':'703','42':'59','47':'64'}
s=re.sub(r'\b(?:'+'|'.join(numbers)+r')\b',lambda m:numbers[m.group()],s)
# The new explicit finite controls are separate from the independently reconstructed payload declarations.
change("for p,d in root['checked_files'].items():add(declared,p,d)","for row in params['additional_control_refs']:docref(row);add(declared,row['path'],row['sha256'])\nfor p,d in root['checked_files'].items():add(declared,p,d)")
start=s.index('oldchunks=');end=s.index("policy={'lock'",start)
s=s[:start]+'''newchunks=['9c7cf9','945b4f','9a35e0','e98a5f','d92acb']
# Reproduction uses the pure author renderer only after independent receipt/history/pin reconstruction.
derive_bytes=raw(params['derive_source']['path'],params['derive_source']['sha256']);derive_scope={'__name__':'peer_pure_source_renderer'}
exec(compile(derive_bytes,params['derive_source']['path'],'exec',dont_inherit=True,optimize=0),derive_scope)
expected,_,_=derive_scope['derive_worker'](old,declared,params['complete_history']['path'],history,{'file_count':12441,'directory_count_including_root':721,'regular_file_bytes':97433822},failed,params['failed_receipt_declared']['path'],118,markers['kind_counts'],params['failure_summary'])
check('full worker source reproduction from independently reconstructed retained inputs',new==expected)
begin,end='    need(not DEST.exists()',"    report = {'schema':"
check('archive/readback/inventory block exactly inherited',old[old.index(begin):old.index(end)]==new[new.index(begin):new.index(end)])
check('final inventory/archive hash check retained',"need(inventory(controls) == before and sha(archive) == archive_sha, 'final preservation anchors changed')"in new)
check('exact absent stop action source clause',"'stop_action' not in receipt"in nd['main'][1]and "receipt['stop_action']"not in nd['main'][1])
oldroot=buffers[str(OR/'launch.py')].decode();newroot=buffers[str(RH/'launch.py')].decode()
expected=oldroot.replace('generation6','generation7').replace('persistent-string-promotion-failure-v6','persistent-string-promotion-failure-v7').replace("len(history['leaders'])==582 and len(history['required_absent_pids'])==47","len(history['leaders'])==703 and len(history['required_absent_pids'])==64").replace('complete582/47 history','complete703/64 history')
check('independent exact full launcher reconstruction',newroot==expected)
rd=defs(ast.parse(oldroot),oldroot);rn=defs(ast.parse(newroot),newroot)
for name in rd:
    if name!='main':check('unchanged root launcher helper '+name,rd[name]==rn[name])
conservation=docref(config['conservation_peer'])
check('separate independent main/AST conservation peer passed',conservation['source_conservation_review_passed']is True and conservation['blocking_findings']==[])
for p,d in conservation['checked_files'].items():raw(p,d)
check('conservation peer binds these exact concrete files',conservation['checked_files'].get(str(H/'worker.py'))==known['worker.py']and conservation['checked_files'].get(str(RH/'launch.py'))==checked[str(RH/'launch.py')])
'''+s[end:]
# Explicitly record current source-only scope rather than stale human-readable predecessor labels.
s=s.replace("'exact signed timeout failure'","'exact compiler syntax failure and absent stop action'").replace("'source_control_boundary':'Metadata excludes retained persistent599 row only; exact582/47 vector.","'source_control_boundary':'Metadata excludes retained persistent599 row only; exact703/64 vector.")
ast.parse(s);(O/'review-source.py').open('x').write(s)
(O/'review-source-derivation.json').open('x').write(json.dumps({'baseline':{'path':str(old),'sha256':hashlib.sha256(old.read_bytes()).hexdigest()},'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_only':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2)+'\n')
print(json.dumps({'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_only':True},sort_keys=True))
