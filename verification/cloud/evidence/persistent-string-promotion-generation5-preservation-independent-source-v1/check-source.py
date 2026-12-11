"""Independent static/source and finite descriptor checks. Never run worker/main."""
import ast, hashlib, json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-generation5-preservation-source-v1'
O=E/'persistent-string-promotion-generation4-preservation-source-v2'
M=E/'persistent-string-promotion-generation5-preservation-metadata-v1'
HERE=Path(__file__).parent
checked={}; cases=[]
def read(p,expected=None):
    b=p.read_bytes(); h=hashlib.sha256(b).hexdigest()
    if expected is not None: assert h==expected,(str(p),h)
    checked[str(p)]=h
    return b
def js(p,expected=None):return json.loads(read(p,expected))
def case(name,value):
    assert value,name
    cases.append(name)
def dump(n):return ast.dump(n,include_attributes=False)
def assignments(t):return {n.targets[0].id:n for n in t.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
s=read(H/'worker.py','19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a').decode()
old=read(O/'worker.py','08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89').decode()
t,ot=ast.parse(s),ast.parse(old); a,oa=assignments(t),assignments(ot)
defs={n.name:n for n in t.body if isinstance(n,ast.FunctionDef)}; prior={n.name:n for n in ot.body if isinstance(n,ast.FunctionDef)}
case('same sixteen definitions',set(defs)==set(prior) and len(defs)==16)
for k in sorted(defs):
    if k!='main':case('exact helper bytes '+k,ast.get_source_segment(s,defs[k])==ast.get_source_segment(old,prior[k]))
changed={k for k in a if dump(a[k])!=dump(oa[k])}
case('only nine module assignments changed',changed=={'BUILD','OUTER','DEST','FAILED','SOURCE','COLLECTION','TEMPLATE','HISTORY','PINS'})
rest=lambda tree:[dump(n) for n in tree.body if not (isinstance(n,ast.FunctionDef) and n.name=='main') and not (isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in changed)]
case('all other module AST conserved',rest(t)==rest(ot))
begin='    need(not DEST.exists()';end="    report = {'schema':"
case('archive creation readback complete envelope and reinventory byte-identical',s[s.index(begin):s.index(end)]==old[old.index(begin):old.index(end)])
tail="    save(DEST / 'archive-manifest.json', report)"
case('final manifest and third input check conserved',s[s.index(tail):]==old[old.index(tail):])
pins=ast.literal_eval(a['PINS'].value.generators[0].iter.func.value)
recipe=js(H/'launch-recipe.json','1b66732ff31c54b89db0771fa6dd4aea6ba9d9ea76633c77e2579aa5cc0769ee')
oldrecipe=js(O/'launch-recipe.json','6f94128892e8c996e822b0db07c5895427545efd2a01e480d36ce9f78c28e4dd')
metahashes={'history.json':'f1bf116668eb1c75d3dcc5bc1025a484e8eb024320a7d45ac801c487586b2113','generation-census.json':'880145b5d063505a23953e5a546226924eab283a487530e78c748ba67bf24483','marker-pins.json':'75acea23a6bd921c30d86d899d26ed69f83cea611717c242234521897338a783','declared-command-inputs.json':'e1b11937745e2ba50530d0e37de91be2d72752de912632778d4ead5f0dc81687'}
meta={k:js(M/k,v) for k,v in metahashes.items()}; hist=meta['history.json']; census=meta['generation-census.json']; markers=meta['marker-pins.json']; declared=meta['declared-command-inputs.json']
rootpath=C/'persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json';rootsha='e4b5843198db776bafa6c439f156937501eca072faeebc172383422b20faf014';root=js(rootpath,rootsha)
case('exact declared closure census',len(declared['declared_inputs'])==951 and len(declared['declared_raw_evidence'])==574 and len(declared['command_receipts'])==115)
case('exact marker source census',len(markers['checked_files'])==689 and markers['fresh_compiles']==112 and markers['original_partial_reuse']==577)
expected={}
def merge(mapping):
    for k,v in mapping.items():
        assert k not in expected or expected[k]==v,('conflicting closed metadata pin',k)
        expected[k]=v
merge(root['checked_files'])
for original,ref in root['retained_copies'].items():
    assert root['checked_files'][original]==ref['sha256']
    merge({original:ref['sha256'],ref['path']:ref['sha256']})
merge({str(rootpath):rootsha,**{str(M/k):v for k,v in metahashes.items()}})
merge(declared['declared_inputs']);merge(declared['declared_raw_evidence']);merge({x['path']:x['sha256'] for x in declared['command_receipts']});merge(markers['checked_files'])
B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v5')
source=R/'rocq/AguaLArenaPoolCopy0.v';sourcehash='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'
loop='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
before=E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v';beforehash='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
merge({str(source):sourcehash,str(B/source.name):sourcehash,str(R/'rocq/AguaLArenaPoolCopy0Loop.v'):loop,str(B/'AguaLArenaPoolCopy0Loop.v'):loop,str(before):beforehash})
merge({str(E/'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json'):'63bd44c6076c7c7eb1bd6c34f2bde24fd34be806370c9ca7e6c1fe47517dfba5',str(E/'persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json'):'f5cdf9d3b81aa72f68b78e6682891853b1f1da1c7aefe2bced6b80d5df7b6a80',str(E/'persistent-string-promotion-gate-materialization-source-v2/guard-command-template.json'):'a1108d21616e03893af9416609a269dc0a81425b1ae1f0885d35fc15decb7cc3'})
merge({oldrecipe[k]['path']:oldrecipe[k]['sha256'] for k in ('python','runner')})
case('exact closed worker pins from independent metadata union',pins==dict(sorted(expected.items())) and len(pins)==2480)
case('direct failed SOURCE available with exact staged bytes declared',pins[str(source)]==pins[str(B/source.name)]==sourcehash)
case('historical Loop remains distinct current Loop9b',pins[str(before)]==beforehash and pins[str(R/'rocq/AguaLArenaPoolCopy0Loop.v')]==pins[str(B/'AguaLArenaPoolCopy0Loop.v')]==loop)
case('all four direct PINS lookups have statically bound entries',{dump(x.slice) for x in ast.walk(defs['main']) if isinstance(x,ast.Subscript) and isinstance(x.value,ast.Name) and x.value.id=='PINS'}=={dump(ast.parse('SOURCE',mode='eval').body),dump(ast.parse('HISTORY',mode='eval').body),dump(ast.parse('Path(argv[-2])',mode='eval').body)})
case('history counts and prior prefix retained',len(hist['leaders'])==466 and len(hist['prior_leaders'])==351 and hist['leaders'][:351]==hist['prior_leaders'] and hist['leaders'][351:]==hist['new_leaders'])
case('receipt vector same115 source order',hist['command_receipts']==declared['command_receipts'] and len(hist['new_leaders'])==115)
case('leader process groups unique',len({x['pgrp'] for x in hist['leaders']})==466)
case('control union exactly prior plus five observed',hist['required_absent_pids']==sorted(set(hist['prior_controls'])|set([105111,105113,105114,105115,105205])) and len(hist['required_absent_pids'])==38)
case('no fabricated producer raw row',len(hist['observed_per_attempt_control_rows'])==4 and hist['excluded_persistent_executor']['pid']==599 and 'no raw producer' in hist['producer_control_basis'])
case('no current absence or metadata ordinary job',hist['fresh_current_absence_observed'] is False and hist['ordinary_jobs_added_for_metadata'] is False)
case('exact full failedtree stat census',tuple(census[k] for k in ('file_count','directory_count_including_root','regular_file_bytes'))==(12411,718,99085223) and census['whole_generation_content_hashes_computed'] is False)
case('metadata remains unaccepted failed generation',root['whole_failed_generation_archived'] is False and root['proof_acceptance'] is False and root['full_port_complete'] is False)
case('history refs same worker and recipe',recipe['history']==recipe['failed_proof_history']=={'path':str(M/'history.json'),'sha256':metahashes['history.json']})
extras={recipe[k]['path']:recipe[k]['sha256'] for k in ('worker','loader')}
case('exact2482 runner union',recipe['exact_input_sha256']==dict(sorted({**pins,**extras}.items())) and len(recipe['exact_input_sha256'])==2482)
loader=read(H/'exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
case('loader exact predecessor bytes',loader==read(O/'exact-source-dispatch-guard.py.txt'))
case('worker exact seven argv with correct source hash routing',recipe['worker_command_argv']==[recipe['python']['path'],'-I','-B','-c',loader.decode(),str(H/'worker.py'),'19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a'])
av=recipe['runner_command_argv'];i,j,k=av.index('--input'),av.index('--output'),av.index('--')
prefix=list(oldrecipe['runner_command_argv'][:oldrecipe['runner_command_argv'].index('--input')]);prefix[prefix.index('--evidence')+1]='/workspace/.proof-native/persistent-string-promotion-generation5-preservation-jobs-v1'
case('exact runner flags retain policy and selected interpreter',av[:i]==prefix)
case('exact sorted declared inputs once each',av[i:j]==[x for p in sorted(recipe['exact_input_sha256']) for x in ('--input',p)])
dest=E/'persistent-string-promotion-failure-v5';outputs=[str(dest/n) for n in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]
case('exact four exclusive generation5 outputs',recipe['expected_output_paths']==outputs and av[j:k]==[x for p in outputs for x in ('--output',p)])
case('exact dispatched worker argv suffix',av[k+1:]==recipe['worker_command_argv'])
case('same resource policy no cap relaxation',recipe['policy']==oldrecipe['policy']=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600})
ad=recipe['future_root_admission'];case('fresh admission466groups38controls9GiBheadroom2GiBdisk',ad=={**oldrecipe['future_root_admission'],'all_required_control_pids':hist['required_absent_pids'],'fresh_complete_leader_scan_count':466} and ad['minimum_effective_headroom_bytes']==9*2**30 and ad['minimum_disk_free_bytes']==2*2**30)
case('recipe remains inert',all(recipe[k] is False for k in ('ready','actual_job_started','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')) and all(recipe[k] is None for k in ('actual_fresh_absence','actual_resources','actual_root_activation','actual_terminal_collection','root_source_review','independent_source_review')))
scope={'schema':'persistent_string_promotion_generation5_independent_source_checks_v1','passed':len(cases),'cases':cases,'checked_files':checked,'runtime_input_map_dereferenced':False,'worker_or_archive_helpers_called':False,'current_process_resource_observation':False,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'source-check-results.json').open('x') as f:json.dump(scope,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'passed':len(cases),'checked_files':len(checked),'worker_pins':len(pins),'runner_inputs':len(recipe['exact_input_sha256']),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
